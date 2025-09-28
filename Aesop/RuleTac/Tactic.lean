/-
Copyright (c) 2022 Jannis Limperg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jannis Limperg, Kaiyu Yang
-/

import Aesop.RuleTac.Basic
import Aesop.Script.Step
import Lean

open Lean Lean.Meta Lean.Elab.Tactic
open Lean.Meta
open Lean.Elab.Tactic (TacticM evalTactic withoutRecover)

namespace Aesop.RuleTac

-- Precondition: `decl` has type `TacticM Unit`.
unsafe def tacticMImpl (decl : Name) : RuleTac :=
  SingleRuleTac.toRuleTac λ input => do
    let tac ← evalConst (TacticM Unit) decl
    let goals ← Elab.Tactic.run input.goal tac |>.run'
    let goals ← goals.mapM (mvarIdToSubgoal (parentMVarId := input.goal) · ∅)
    return (goals.toArray, none, none)

-- Precondition: `decl` has type `TacticM Unit`.
@[implemented_by tacticMImpl]
opaque tacticM (decl : Name) : RuleTac

-- Precondition: `decl` has type `RuleTac`.
unsafe def ruleTacImpl (decl : Name) : RuleTac := λ input => do
  let tac ← evalConst RuleTac decl
  tac input

-- Precondition: `decl` has type `RuleTac`.
@[implemented_by ruleTacImpl]
opaque ruleTac (decl : Name) : RuleTac

-- Precondition: `decl` has type `SimpleRuleTac`.
unsafe def singleRuleTacImpl (decl : Name) : RuleTac :=
  SingleRuleTac.toRuleTac λ input => do
    let tac ← evalConst SingleRuleTac decl
    tac input

-- Precondition: `decl` has type `SimpleRuleTac`.
@[implemented_by singleRuleTacImpl]
opaque singleRuleTac (decl : Name) : RuleTac

/--
Elaborates and runs the given tactic syntax `stx`. The syntax `stx` must be of
kind `tactic` or `tacticSeq`.
-/
def tacticStx (stx : Syntax) : RuleTac :=
  SingleRuleTac.toRuleTac λ input => do
    let preState ← saveState
    let tac := withoutRecover $ evalTactic stx
    let postGoals := (← Elab.Tactic.run input.goal tac |>.run').toArray
    let postState ← saveState
    let tacticBuilder : Script.TacticBuilder := do
      if stx.isOfKind `tactic then
        return .unstructured ⟨stx⟩
      else if stx.isOfKind ``Parser.Tactic.tacticSeq then
        let stx := ⟨stx⟩
        (.unstructured ·) <$> `(tactic| ($stx:tacticSeq))
      else
        throwError "expected either a single tactic or a sequence of tactics"
    let step := {
      preGoal := input.goal
      tacticBuilders := #[tacticBuilder]
      preState, postState, postGoals
    }
    let postGoals ←
      postGoals.mapM (mvarIdToSubgoal (parentMVarId := input.goal) · ∅)
    return (postGoals, some #[step], none)

-- Precondition: `decl` has type `TacGen`.
unsafe def tacGenImpl (decl : Name) : RuleTac := λ input => do
  let tacGen ← evalConst TacGen decl
  let initialState ← saveState
  let suggestions ← tacGen input.goal
  let mut apps := Array.mkEmpty suggestions.size
  let mut errors : Array (String × Exception) := Array.mkEmpty suggestions.size
  let initGoalState ← Lean.Meta.ppGoal input.goal
  let initGoalStr := toString initGoalState

  -- 生成当前目标的唯一ID
  let currentGoalId := s!"goal_{input.goal.name}"

  -- 输出探索开始信息
  IO.print "\n"
  IO.print "🔍 [Aesop.LLM] 开始探索新目标\n"
  IO.print s!"NODE_TYPE:GOAL|NODE_ID:{currentGoalId}\n"
  IO.print s!"📋 目标状态:\n{initGoalStr}\n"
  IO.print s!"🎯 共获得 {suggestions.size} 个候选策略\n"
  IO.print "============================================================\n"

  for (tacticStr, successProbability) in suggestions do
    initialState.restore
    let env ← getEnv
    let idx := suggestions.toList.indexOf (tacticStr, successProbability)
    try
      -- 生成策略的唯一ID
      let strategyId := s!"strategy_{idx + 1}_{currentGoalId}"

      -- 输出当前尝试的策略信息
      IO.print "\n"
      IO.print s!"🚀 [{idx + 1}/{suggestions.size}] 尝试策略: {tacticStr}\n"
      IO.print s!"📊 成功概率: {Float.round (successProbability * 100.0) / 100.0}\n"

      let some successProbability := some (Percent.ofFloat' successProbability)
        | throwError "invalid success probability '{successProbability}', must be between 0 and 1"
      let .ok stx :=
        Parser.runParserCategory env `tactic tacticStr (fileName := "<stdin>")
        | throwError "failed to parse tactic syntax{indentD tacticStr}"
      let postGoals := (← run input.goal (evalTactic stx) |>.run').toArray
      let postState ← saveState
      if let some proof ← getExprMVarAssignment? input.goal then
        if ← hasSorry proof then
          throwError "generated proof contains sorry"
      let step := {
        preState := initialState
        preGoal := input.goal
        tacticBuilders := #[return .unstructured ⟨stx⟩]
        postState, postGoals
      }
      let postGoals ←
        postGoals.mapM (mvarIdToSubgoal (parentMVarId := input.goal) · ∅)
      apps := apps.push {
        goals := postGoals
        scriptSteps? := some #[step]
        successProbability? := successProbability
        postState
      }

      -- 输出策略应用成功的详细信息
      let isComplete := postGoals.isEmpty
      IO.print s!"NODE_TYPE:STRATEGY|NODE_ID:{strategyId}|PARENT_ID:{currentGoalId}|STATUS:SUCCESS|COMPLETE:{isComplete}\n"
      IO.print "✅ 策略应用成功!\n"
      if isComplete then
        IO.print "🎉 目标已完全解决!\n"
      else
        IO.print s!"🌿 产生 {postGoals.size} 个子目标:\n"
        for subgoalIdx in [0:postGoals.size] do
          let postGoal := postGoals[subgoalIdx]!
          let subgoalId := s!"goal_{postGoal.mvarId.name}"
          let postGoalState ← Lean.Meta.ppGoal postGoal.mvarId
          let postGoalStr := toString postGoalState
          IO.print s!"NODE_TYPE:GOAL|NODE_ID:{subgoalId}|PARENT_ID:{strategyId}\n"
          IO.print "  📌 子目标:\n"
          -- 缩进显示子目标内容
          for line in postGoalStr.splitOn "\n" do
            if line.trim != "" then
              IO.print s!"    {line}\n"

      IO.print "----------------------------------------\n"

    catch e =>
      -- 生成策略的唯一ID（即使失败也需要ID）
      let strategyId := s!"strategy_{idx + 1}_{currentGoalId}"

      -- 输出策略失败信息
      IO.print s!"NODE_TYPE:STRATEGY|NODE_ID:{strategyId}|PARENT_ID:{currentGoalId}|STATUS:FAILED\n"
      IO.print s!"❌ 策略失败: {tacticStr}\n"
      let errorMsg ← e.toMessageData.toString
      IO.print s!"💥 错误详情: {errorMsg}\n"
      errors := errors.push (tacticStr, e)
      IO.print "----------------------------------------\n"

  -- 输出探索总结
  IO.print "\n"
  IO.print "📈 探索总结:\n"
  IO.print s!"  • 成功策略: {apps.size}\n"
  IO.print s!"  • 失败策略: {errors.size}\n"
  IO.print s!"  • 总计尝试: {suggestions.size}\n"

  if apps.isEmpty then
    IO.print "💥 所有策略均失败，探索终止\n"
    throwError "Failed to apply any tactics generated. Errors:{indentD $ MessageData.joinSep (errors.toList.map (λ (tac, e) => m!"{tac}: {e.toMessageData}")) "\n"}"
  else
    IO.print s!"🎯 找到 {apps.size} 个可行路径\n"

  IO.print "============================================================\n"
  return ⟨apps⟩

-- Precondition: `decl` has type `TacGen`.
@[implemented_by tacGenImpl]
opaque tacGen (decl : Name) : RuleTac

end Aesop.RuleTac
