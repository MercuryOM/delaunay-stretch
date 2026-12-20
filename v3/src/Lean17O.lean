import Ladder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Lean17O: 每步选轨的梯形图价格上界与 N 倍粗界（纯组合层）

本文件对应第 17 轮任务 O 组及《结构定理修订稿》§2“一个仅用于固定 N 的粗界”。
仅使用 `DT.Ladder` 中的 `Step`、`advance`、`finish`、`price`（以及可选的 `Travel` 联系），
不依赖任何几何层输入，不改动任何上游文件。

核心结论：
1. 对任意步骤列表与任意每步选轨方案（配对列表 `List (Step × Bool)`、`zip` 双列表形式、
   以及 `Fin ss.length → Bool` 下标形式），均有
   `price ss ≤ 所选轨长总和 + 选轨改变处门费总和`。
   在相邻两步 `k`（选轨 `cₖ`）与 `k+1`（选轨 `cₖ₊₁`）且 `cₖ ≠ cₖ₊₁` 时，
   计入第 `k` 步出口门费 `sₖ.gate`；同轨不计门费；首步入门及末步出门均不计门费。
   该主不等式不要求 `0 ≤ s.gate`。
2. 该上界同时由一条显式的 `DT.Ladder.Travel` 路径精确实现。
3. 若每步所选轨长 `≤ R`，且每次选轨改变处门费 `≤ G`（且 `0 ≤ G`），则
   - `price ss ≤ ss.length * R + (ss.length - 1 : ℕ) * G`（对所有 `ss`，含空表）
   - 若 `ss ≠ []`，`price ss ≤ (ss.length : ℝ) * R + ((ss.length : ℝ) - 1) * G`
   - `price ss ≤ (ss.length : ℝ) * (R + G)`（N 倍粗界，对所有 `ss`）
4. 以 `R = (π / 2) * D`、`G = √2 * D`（`0 ≤ D`）代入，即得 §2 粗界常数形式：
   `price ss ≤ (N * (π / 2) + (N - 1) * √2) * D`（`N = ss.length ≥ 1`）与
   `price ss ≤ N * (π / 2 + √2) * D`（所有 `N`）。
   几何层只需提供单盘短弧 `≤ (π / 2) * D` 与异号相邻圆心门弦 `≤ √2 * D`（对应 M、N 组）。
-/

namespace DT.Lean17O

open DT.Ladder
open scoped BigOperators

section Monotonicity

theorem advance_le_stay (s : Step) (p : Pair) (i : Bool) :
    advance s p i ≤ p i + s.rail i :=
  min_le_left _ _

theorem advance_le_swap (s : Step) (p : Pair) (i : Bool) :
    advance s p (!i) ≤ p i + s.rail i + s.gate := by
  simp [advance, Bool.not_not]

theorem advance_le_step (s : Step) (p : Pair) (c d : Bool) :
    advance s p d ≤ p c + s.rail c + (if c = d then 0 else s.gate) := by
  by_cases h : c = d
  · subst h
    simpa using advance_le_stay s p c
  · have hd : d = !c := by cases c <;> cases d <;> simp at h ⊢
    subst hd
    simpa [h] using advance_le_swap s p c

theorem advance_mono (s : Step) {p q : Pair} (h : ∀ i, p i ≤ q i) (i : Bool) :
    advance s p i ≤ advance s q i :=
  min_le_min (add_le_add_left (h i) _) (add_le_add_left (add_le_add_left (h (!i)) _) _)

theorem finish_mono (ss : List Step) {p q : Pair} (h : ∀ i, p i ≤ q i) (i : Bool) :
    finish ss p i ≤ finish ss q i := by
  induction ss generalizing p q with
  | nil => exact h i
  | cons s ss ih => exact ih (fun j => advance_mono s h j)

end Monotonicity

section RouteDefs

/-- 每步所选轨长总和。 -/
def railSum : List (Step × Bool) → ℝ
  | [] => 0
  | (s, c) :: rest => s.rail c + railSum rest

/-- 选轨发生改变处的步骤列表（取切换前一步，其 `gate` 即相邻两步间的共享门费）。 -/
def switches : List (Step × Bool) → List Step
  | [] => []
  | [_] => []
  | (s, c) :: (t, d) :: rest =>
      (if c = d then [] else [s]) ++ switches ((t, d) :: rest)

/-- 选轨改变处的门费总和。 -/
def switchGateSum (xs : List (Step × Bool)) : ℝ :=
  ((switches xs).map Step.gate).sum

/-- 选轨改变次数。 -/
def switchCount (xs : List (Step × Bool)) : ℕ :=
  (switches xs).length

/-- 沿指定选轨方案行走的总费用：所选轨长总和加换轨门费总和。 -/
def routeCost (xs : List (Step × Bool)) : ℝ :=
  railSum xs + switchGateSum xs

/-- 方案首步所选轨道（空表取默认值 `true`）。 -/
def headRail : List (Step × Bool) → Bool
  | [] => true
  | (_, c) :: _ => c

/-- 方案末步所选轨道（空表取默认值 `true`）。 -/
def lastRail : List (Step × Bool) → Bool
  | [] => true
  | [(_, c)] => c
  | _ :: t :: rest => lastRail (t :: rest)

@[simp] theorem railSum_nil : railSum [] = 0 := rfl
@[simp] theorem railSum_cons (s : Step) (c : Bool) (rest : List (Step × Bool)) :
    railSum ((s, c) :: rest) = s.rail c + railSum rest := rfl

@[simp] theorem switches_nil : switches [] = [] := rfl
@[simp] theorem switches_singleton (x : Step × Bool) : switches [x] = [] := rfl
theorem switches_cons_cons (s t : Step) (c d : Bool) (rest : List (Step × Bool)) :
    switches ((s, c) :: (t, d) :: rest) =
      (if c = d then [] else [s]) ++ switches ((t, d) :: rest) := rfl

@[simp] theorem switchGateSum_nil : switchGateSum [] = 0 := rfl
@[simp] theorem switchGateSum_singleton (x : Step × Bool) : switchGateSum [x] = 0 := rfl
theorem switchGateSum_cons_cons (s t : Step) (c d : Bool) (rest : List (Step × Bool)) :
    switchGateSum ((s, c) :: (t, d) :: rest) =
      (if c = d then 0 else s.gate) + switchGateSum ((t, d) :: rest) := by
  unfold switchGateSum
  rw [switches_cons_cons]
  by_cases h : c = d <;> simp [h]

@[simp] theorem switchCount_nil : switchCount [] = 0 := rfl
@[simp] theorem switchCount_singleton (x : Step × Bool) : switchCount [x] = 0 := rfl
theorem switchCount_cons_cons (s t : Step) (c d : Bool) (rest : List (Step × Bool)) :
    switchCount ((s, c) :: (t, d) :: rest) =
      (if c = d then 0 else 1) + switchCount ((t, d) :: rest) := by
  unfold switchCount
  rw [switches_cons_cons]
  by_cases h : c = d <;> simp [h, Nat.add_comm]

@[simp] theorem routeCost_nil : routeCost [] = 0 := by simp [routeCost]
@[simp] theorem routeCost_singleton (s : Step) (c : Bool) : routeCost [(s, c)] = s.rail c := by
  simp [routeCost]

theorem routeCost_cons_cons (s t : Step) (c d : Bool) (rest : List (Step × Bool)) :
    routeCost ((s, c) :: (t, d) :: rest) =
      s.rail c + (if c = d then 0 else s.gate) + routeCost ((t, d) :: rest) := by
  simp only [routeCost, railSum_cons, switchGateSum_cons_cons]
  ring

theorem switchCount_le (xs : List (Step × Bool)) :
    switchCount xs ≤ xs.length - 1 := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    cases rest with
    | nil => simp
    | cons y rest' =>
      rcases x with ⟨s, c⟩
      rcases y with ⟨t, d⟩
      rw [switchCount_cons_cons]
      have h1 : (if c = d then 0 else 1) ≤ 1 := by split <;> omega
      simp only [List.length_cons] at ih ⊢
      omega

theorem switches_mem_steps {xs : List (Step × Bool)} {s : Step} (hs : s ∈ switches xs) :
    s ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simp at hs
  | cons x rest ih =>
    cases rest with
    | nil => simp at hs
    | cons y rest' =>
      rcases x with ⟨s₀, c⟩
      rcases y with ⟨t, d⟩
      rw [switches_cons_cons, List.mem_append] at hs
      rcases hs with hs | hs
      · by_cases h : c = d
        · simp [h] at hs
        · simp [h] at hs
          subst hs
          exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hs)

theorem switches_eq_nil_of_const (ss : List Step) (b : Bool) :
    switches (ss.map fun s => (s, b)) = [] := by
  induction ss with
  | nil => rfl
  | cons s rest ih =>
    cases rest with
    | nil => rfl
    | cons t rest' =>
      simpa [switches_cons_cons] using ih

theorem railSum_map_const (ss : List Step) (b : Bool) :
    railSum (ss.map fun s => (s, b)) = (ss.map fun s => s.rail b).sum := by
  induction ss with
  | nil => simp
  | cons s rest ih => simp [ih]

end RouteDefs

section MainInequality

/-- 主引理：从任意初始费用向量 `p` 出发，沿给定选轨方案行走至末步所选轨道，
    `finish` 不超过初始费用 `p (headRail xs)` 加方案总费用 `routeCost xs`。
    不要求门费非负，也不依赖任何几何假设。 -/
theorem finish_le_routeCost (xs : List (Step × Bool)) (p : Pair) (hne : xs ≠ []) :
    finish (xs.map Prod.fst) p (lastRail xs) ≤ p (headRail xs) + routeCost xs := by
  induction xs generalizing p with
  | nil => contradiction
  | cons x rest ih =>
    rcases x with ⟨s, c⟩
    cases rest with
    | nil =>
      simpa [finish, headRail, lastRail, routeCost] using advance_le_stay s p c
    | cons y rest' =>
      rcases y with ⟨t, d⟩
      have htail := ih (advance s p) (List.cons_ne_nil _ _)
      have hstep := advance_le_step s p c d
      change finish (t :: rest'.map Prod.fst) (advance s p) (lastRail ((t, d) :: rest')) ≤
        p c + routeCost ((s, c) :: (t, d) :: rest')
      rw [routeCost_cons_cons]
      have hhead : headRail ((t, d) :: rest') = d := rfl
      rw [hhead] at htail
      change finish (List.map Prod.fst ((t, d) :: rest')) (advance s p) (lastRail ((t, d) :: rest')) ≤
        p c + ((s.rail c + if c = d then 0 else s.gate) + routeCost ((t, d) :: rest'))
      linarith

theorem finish_flat_zero_le_routeCost (xs : List (Step × Bool)) :
    finish (xs.map Prod.fst) (flat 0) (lastRail xs) ≤ routeCost xs := by
  cases xs with
  | nil => simp [finish, flat, routeCost]
  | cons x rest =>
    simpa [flat] using finish_le_routeCost (x :: rest) (flat 0) (List.cons_ne_nil _ _)

/-- 核心定理（配对列表形式）：对任意每步选轨方案 `xs : List (Step × Bool)`，
    `price` 不超过所选轨长总和加选轨改变处门费总和。 -/
theorem price_le_routeCost (xs : List (Step × Bool)) :
    price (xs.map Prod.fst) ≤ railSum xs + switchGateSum xs := by
  change min (finish (xs.map Prod.fst) (flat 0) true)
    (finish (xs.map Prod.fst) (flat 0) false) ≤ routeCost xs
  cases hlast : lastRail xs with
  | true =>
    exact (min_le_left _ _).trans (hlast ▸ finish_flat_zero_le_routeCost xs)
  | false =>
    exact (min_le_right _ _).trans (hlast ▸ finish_flat_zero_le_routeCost xs)

/-- 附加联系：`routeCost` 不仅是 `finish` 的上界，还被一条合法的 `DT.Ladder.Travel` 路径精确实现。 -/
private theorem travel_append_step {ss : List Step} {p : Pair} {c : Bool} {w : ℝ}
    (tr : Travel ss p c w) (s : Step) (d : Bool) :
    Travel (ss ++ [s]) p d (w + s.rail c + (if c = d then 0 else s.gate)) := by
  by_cases h : c = d
  · subst h
    simpa using Travel.stay s tr
  · have hd : d = !c := by cases c <;> cases d <;> simp at h ⊢
    subst hd
    have tr' := Travel.swap (i := !c) s (by simpa [Bool.not_not] using tr)
    simpa [h, Bool.not_not] using tr'

private theorem travel_of_route_aux (pref : List Step) (p : Pair) (w : ℝ)
    (xs : List (Step × Bool)) (hne : xs ≠ [])
    (tr : Travel pref p (headRail xs) w) :
    Travel (pref ++ xs.map Prod.fst) p (lastRail xs) (w + routeCost xs) := by
  induction xs generalizing pref w with
  | nil => contradiction
  | cons x rest ih =>
    rcases x with ⟨s, c⟩
    cases rest with
    | nil =>
      have tr' := Travel.stay s tr
      simpa [headRail, lastRail, routeCost, add_assoc] using tr'
    | cons y rest' =>
      rcases y with ⟨t, d⟩
      have tr' := travel_append_step tr s d
      have h := ih (pref ++ [s]) (w + s.rail c + (if c = d then 0 else s.gate))
        (List.cons_ne_nil _ _) tr'
      have heq_list : pref ++ [s] ++ ((t, d) :: rest').map Prod.fst =
          pref ++ ((s, c) :: (t, d) :: rest').map Prod.fst := by
        simp [List.append_assoc]
      have heq_cost : w + s.rail c + (if c = d then 0 else s.gate) +
          routeCost ((t, d) :: rest') =
          w + routeCost ((s, c) :: (t, d) :: rest') := by
        rw [routeCost_cons_cons]
        ring
      rw [heq_list, heq_cost] at h
      exact h

theorem travel_of_route (xs : List (Step × Bool)) (p : Pair) (hne : xs ≠ []) :
    Travel (xs.map Prod.fst) p (lastRail xs) (p (headRail xs) + routeCost xs) := by
  simpa using travel_of_route_aux [] p (p (headRail xs)) xs hne (.nil p (headRail xs))

end MainInequality

section ChoiceAPIs

/-- `zip` 双列表形式。 -/
theorem price_le_routeCost_zip {ss : List Step} {cs : List Bool} (hlen : cs.length = ss.length) :
    price ss ≤ railSum (ss.zip cs) + switchGateSum (ss.zip cs) := by
  have hmap : (ss.zip cs).map Prod.fst = ss := List.map_fst_zip hlen.ge
  simpa [hmap] using price_le_routeCost (ss.zip cs)

/-- 将步骤列表与下标选轨函数 `choice : Fin ss.length → Bool` 打包成配对列表。 -/
def zipChoice (ss : List Step) (choice : Fin ss.length → Bool) : List (Step × Bool) :=
  List.ofFn fun i : Fin ss.length => (ss.get i, choice i)

@[simp] theorem zipChoice_length (ss : List Step) (choice : Fin ss.length → Bool) :
    (zipChoice ss choice).length = ss.length := by
  simp [zipChoice]

@[simp] theorem zipChoice_map_fst (ss : List Step) (choice : Fin ss.length → Bool) :
    (zipChoice ss choice).map Prod.fst = ss := by
  unfold zipChoice
  rw [List.map_ofFn]
  exact List.ofFn_get ss

private theorem railSum_ofFn (n : ℕ) (f : Fin n → Step × Bool) :
    railSum (List.ofFn f) = ∑ i : Fin n, (f i).1.rail (f i).2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, railSum_cons, Fin.sum_univ_succ, ih]

theorem railSum_zipChoice (ss : List Step) (choice : Fin ss.length → Bool) :
    railSum (zipChoice ss choice) = ∑ i : Fin ss.length, (ss.get i).rail (choice i) := by
  simpa [zipChoice] using railSum_ofFn ss.length (fun i => (ss.get i, choice i))

private theorem switchGateSum_ofFn (n : ℕ) (f : Fin n → Step × Bool) :
    switchGateSum (List.ofFn f) =
      ∑ i : Fin (n - 1),
        if (f ⟨i.1, by omega⟩).2 = (f ⟨i.1 + 1, by omega⟩).2 then 0
        else (f ⟨i.1, by omega⟩).1.gate := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [List.ofFn_succ, List.ofFn_succ, switchGateSum_cons_cons]
      have hih := ih (fun j => f j.succ)
      rw [List.ofFn_succ] at hih
      rw [hih]
      change (if (f 0).2 = (f 1).2 then 0 else (f 0).1.gate) +
          ∑ i : Fin m, (if (f i.succ.castSucc).2 = (f i.succ.succ).2 then 0
                        else (f i.succ.castSucc).1.gate) =
        ∑ i : Fin (m + 1), (if (f i.castSucc).2 = (f i.succ).2 then 0
                            else (f i.castSucc).1.gate)
      rw [Fin.sum_univ_succ]
      rfl

theorem switchGateSum_zipChoice (ss : List Step) (choice : Fin ss.length → Bool) :
    switchGateSum (zipChoice ss choice) =
      ∑ i : Fin (ss.length - 1),
        if choice ⟨i.1, by omega⟩ = choice ⟨i.1 + 1, by omega⟩ then 0
        else (ss.get ⟨i.1, by omega⟩).gate := by
  simpa [zipChoice] using switchGateSum_ofFn ss.length (fun i => (ss.get i, choice i))

/-- 核心定理（`Fin ss.length → Bool` 下标形式）：
    任意每步选轨 `choice` 下，`price ss` 不超过所选轨长总和加选轨改变处门费总和。 -/
theorem price_le_routeCost_fn (ss : List Step) (choice : Fin ss.length → Bool) :
    price ss ≤ railSum (zipChoice ss choice) + switchGateSum (zipChoice ss choice) := by
  simpa [zipChoice_map_fst] using price_le_routeCost (zipChoice ss choice)

/-- 核心定理（显式 `∑` 形式）。 -/
theorem price_le_sum_fn (ss : List Step) (choice : Fin ss.length → Bool) :
    price ss ≤
      (∑ i : Fin ss.length, (ss.get i).rail (choice i)) +
      (∑ i : Fin (ss.length - 1),
        if choice ⟨i.1, by omega⟩ = choice ⟨i.1 + 1, by omega⟩ then 0
        else (ss.get ⟨i.1, by omega⟩).gate) := by
  rw [← railSum_zipChoice ss choice, ← switchGateSum_zipChoice ss choice]
  exact price_le_routeCost_fn ss choice

/-- 特例：全程固定走同一侧轨道（无换轨、无需任何门费条件）。 -/
theorem price_le_rail_sum_const (ss : List Step) (b : Bool) :
    price ss ≤ (ss.map fun s => s.rail b).sum := by
  have h := price_le_routeCost (ss.map fun s => (s, b))
  have hmap : (ss.map fun s => (s, b)).map Prod.fst = ss := by
    simp [Function.comp_def]
  rw [hmap, railSum_map_const] at h
  have hsw : switchGateSum (ss.map fun s => (s, b)) = 0 := by
    simp [switchGateSum, switches_eq_nil_of_const]
  linarith

theorem price_le_min_rail_sum (ss : List Step) :
    price ss ≤ min ((ss.map fun s => s.rail true).sum) ((ss.map fun s => s.rail false).sum) :=
  le_min (price_le_rail_sum_const ss true) (price_le_rail_sum_const ss false)

end ChoiceAPIs

section CoarseBounds

theorem railSum_le (xs : List (Step × Bool)) {R : ℝ}
    (hR : ∀ x ∈ xs, x.1.rail x.2 ≤ R) :
    railSum xs ≤ (xs.length : ℝ) * R := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rcases x with ⟨s, c⟩
    have hhead : s.rail c ≤ R := hR (s, c) List.mem_cons_self
    have htail : railSum rest ≤ (rest.length : ℝ) * R :=
      ih (fun y hy => hR y (List.mem_cons_of_mem _ hy))
    simp only [railSum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private theorem list_sum_le_length_mul {α : Type*} (l : List α) (f : α → ℝ) {G : ℝ}
    (h : ∀ a ∈ l, f a ≤ G) : (l.map f).sum ≤ (l.length : ℝ) * G := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem switchGateSum_le_count (xs : List (Step × Bool)) {G : ℝ}
    (hG : ∀ s ∈ switches xs, s.gate ≤ G) :
    switchGateSum xs ≤ (switchCount xs : ℝ) * G :=
  list_sum_le_length_mul (switches xs) Step.gate hG

theorem switchGateSum_le (xs : List (Step × Bool)) {G : ℝ}
    (hG0 : 0 ≤ G) (hG : ∀ s ∈ switches xs, s.gate ≤ G) :
    switchGateSum xs ≤ ((xs.length - 1 : ℕ) : ℝ) * G := by
  calc
    switchGateSum xs ≤ (switchCount xs : ℝ) * G := switchGateSum_le_count xs hG
    _ ≤ ((xs.length - 1 : ℕ) : ℝ) * G := by
      gcongr
      exact_mod_cast switchCount_le xs

/-- 精细 `(N, N - 1)` 粗界（配对列表形式）：仅要求换轨处门费 `≤ G`。 -/
theorem price_le_coarse_route_sub_one (xs : List (Step × Bool)) {R G : ℝ}
    (hG0 : 0 ≤ G)
    (hR : ∀ x ∈ xs, x.1.rail x.2 ≤ R)
    (hG : ∀ s ∈ switches xs, s.gate ≤ G) :
    price (xs.map Prod.fst) ≤ (xs.length : ℝ) * R + ((xs.length - 1 : ℕ) : ℝ) * G :=
  (price_le_routeCost xs).trans (add_le_add (railSum_le xs hR) (switchGateSum_le xs hG0 hG))

/-- `N` 倍粗界（配对列表形式）：对所有 `xs`（含空表）成立。 -/
theorem price_le_coarse_route_N (xs : List (Step × Bool)) {R G : ℝ}
    (hG0 : 0 ≤ G)
    (hR : ∀ x ∈ xs, x.1.rail x.2 ≤ R)
    (hG : ∀ s ∈ switches xs, s.gate ≤ G) :
    price (xs.map Prod.fst) ≤ (xs.length : ℝ) * (R + G) := by
  calc
    price (xs.map Prod.fst)
      ≤ (xs.length : ℝ) * R + ((xs.length - 1 : ℕ) : ℝ) * G :=
        price_le_coarse_route_sub_one xs hG0 hR hG
    _ ≤ (xs.length : ℝ) * R + (xs.length : ℝ) * G := by
        gcongr
        exact_mod_cast Nat.sub_le xs.length 1
    _ = (xs.length : ℝ) * (R + G) := by ring

/-- 精细 `(N, N - 1)` 粗界（`Fin` 选轨形式，对所有 `ss` 含空表成立）：
    只需在选轨改变处 `choice i ≠ choice (i+1)` 满足 `sᵢ.gate ≤ G`。 -/
theorem price_le_coarse_sub_one {ss : List Step} {choice : Fin ss.length → Bool} {R G : ℝ}
    (hG0 : 0 ≤ G)
    (hR : ∀ i : Fin ss.length, (ss.get i).rail (choice i) ≤ R)
    (hG : ∀ i : Fin (ss.length - 1),
      choice ⟨i.1, by omega⟩ ≠ choice ⟨i.1 + 1, by omega⟩ →
      (ss.get ⟨i.1, by omega⟩).gate ≤ G) :
    price ss ≤ (ss.length : ℝ) * R + ((ss.length - 1 : ℕ) : ℝ) * G := by
  have hrail : railSum (zipChoice ss choice) ≤ (ss.length : ℝ) * R := by
    rw [railSum_zipChoice]
    calc
      ∑ i : Fin ss.length, (ss.get i).rail (choice i)
        ≤ ∑ _i : Fin ss.length, R := Finset.sum_le_sum fun i _ => hR i
      _ = (ss.length : ℝ) * R := by simp
  have hgate : switchGateSum (zipChoice ss choice) ≤ ((ss.length - 1 : ℕ) : ℝ) * G := by
    rw [switchGateSum_zipChoice]
    calc
      ∑ i : Fin (ss.length - 1),
          (if choice ⟨i.1, by omega⟩ = choice ⟨i.1 + 1, by omega⟩ then 0
           else (ss.get ⟨i.1, by omega⟩).gate)
        ≤ ∑ _i : Fin (ss.length - 1), G := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases h : choice ⟨i.1, by omega⟩ = choice ⟨i.1 + 1, by omega⟩
          · simp [h, hG0]
          · simp only [h, ↓reduceIte]
            exact hG i h
      _ = ((ss.length - 1 : ℕ) : ℝ) * G := by simp
  exact (price_le_routeCost_fn ss choice).trans (add_le_add hrail hgate)

/-- 精细 `(N, N - 1)` 粗界（非空链，`((ss.length : ℝ) - 1)` 实数减法形式）。 -/
theorem price_le_coarse_sub_one_pos {ss : List Step} {choice : Fin ss.length → Bool} {R G : ℝ}
    (hne : ss ≠ []) (hG0 : 0 ≤ G)
    (hR : ∀ i : Fin ss.length, (ss.get i).rail (choice i) ≤ R)
    (hG : ∀ i : Fin (ss.length - 1),
      choice ⟨i.1, by omega⟩ ≠ choice ⟨i.1 + 1, by omega⟩ →
      (ss.get ⟨i.1, by omega⟩).gate ≤ G) :
    price ss ≤ (ss.length : ℝ) * R + ((ss.length : ℝ) - 1) * G := by
  have hpos : 1 ≤ ss.length := List.length_pos_iff.mpr hne
  have hcast : ((ss.length - 1 : ℕ) : ℝ) = (ss.length : ℝ) - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  simpa [hcast] using price_le_coarse_sub_one hG0 hR hG

/-- `N` 倍粗界（`Fin` 选轨形式，对所有 `ss` 含空表成立）。 -/
theorem price_le_coarse_N {ss : List Step} {choice : Fin ss.length → Bool} {R G : ℝ}
    (hG0 : 0 ≤ G)
    (hR : ∀ i : Fin ss.length, (ss.get i).rail (choice i) ≤ R)
    (hG : ∀ i : Fin (ss.length - 1),
      choice ⟨i.1, by omega⟩ ≠ choice ⟨i.1 + 1, by omega⟩ →
      (ss.get ⟨i.1, by omega⟩).gate ≤ G) :
    price ss ≤ (ss.length : ℝ) * (R + G) := by
  calc
    price ss ≤ (ss.length : ℝ) * R + ((ss.length - 1 : ℕ) : ℝ) * G :=
      price_le_coarse_sub_one hG0 hR hG
    _ ≤ (ss.length : ℝ) * R + (ss.length : ℝ) * G := by
      gcongr
      exact_mod_cast Nat.sub_le ss.length 1
    _ = (ss.length : ℝ) * (R + G) := by ring

/-- `N` 倍粗界（全体门统一上界版本，不区分是否换轨）。 -/
theorem price_le_coarse_N_of_all_gates {ss : List Step} {choice : Fin ss.length → Bool} {R G : ℝ}
    (hG0 : 0 ≤ G)
    (hR : ∀ i : Fin ss.length, (ss.get i).rail (choice i) ≤ R)
    (hG : ∀ s ∈ ss, s.gate ≤ G) :
    price ss ≤ (ss.length : ℝ) * (R + G) :=
  price_le_coarse_N hG0 hR (fun i _ => hG _ (List.get_mem ss ⟨i.1, by omega⟩))

/-- `N` 倍粗界（每步取较短轨版本）。 -/
theorem price_le_coarse_N_of_min_rail {ss : List Step} {R G : ℝ}
    (hG0 : 0 ≤ G)
    (hR : ∀ s ∈ ss, min (s.rail true) (s.rail false) ≤ R)
    (hG : ∀ s ∈ ss, s.gate ≤ G) :
    price ss ≤ (ss.length : ℝ) * (R + G) := by
  classical
  let choice : Fin ss.length → Bool := fun i => decide ((ss.get i).rail true ≤ (ss.get i).rail false)
  apply price_le_coarse_N_of_all_gates (choice := choice) hG0 _ hG
  intro i
  have hm := hR (ss.get i) (List.get_mem ss i)
  by_cases h : (ss.get i).rail true ≤ (ss.get i).rail false
  · change (ss.get i).rail (decide ((ss.get i).rail true ≤ (ss.get i).rail false)) ≤ R
    rw [decide_eq_true h]
    exact (min_eq_left h) ▸ hm
  · have h' : (ss.get i).rail false ≤ (ss.get i).rail true := le_of_not_ge h
    change (ss.get i).rail (decide ((ss.get i).rail true ≤ (ss.get i).rail false)) ≤ R
    rw [decide_eq_false h]
    exact (min_eq_right h') ▸ hm

/-- 结构稿 §2 粗界常数形式（非空链）：
    `P ≤ [N * (π / 2) + (N - 1) * √2] * D`。
    本定理仅做组合汇总，几何界由调用方传入（无需几何）。 -/
theorem price_le_section2_coarse {ss : List Step} {choice : Fin ss.length → Bool} {D : ℝ}
    (hne : ss ≠ []) (hD : 0 ≤ D)
    (hR : ∀ i : Fin ss.length, (ss.get i).rail (choice i) ≤ (Real.pi / 2) * D)
    (hG : ∀ i : Fin (ss.length - 1),
      choice ⟨i.1, by omega⟩ ≠ choice ⟨i.1 + 1, by omega⟩ →
      (ss.get ⟨i.1, by omega⟩).gate ≤ Real.sqrt 2 * D) :
    price ss ≤ ((ss.length : ℝ) * (Real.pi / 2) + ((ss.length : ℝ) - 1) * Real.sqrt 2) * D := by
  have hG0 : 0 ≤ Real.sqrt 2 * D := mul_nonneg (Real.sqrt_nonneg 2) hD
  have h := price_le_coarse_sub_one_pos hne hG0 hR hG
  linarith

/-- 结构稿 §2 的 `N` 倍粗界形式（对所有 `ss`，含空表）：
    `P ≤ N * (π / 2 + √2) * D`。 -/
theorem price_le_section2_coarse_N {ss : List Step} {choice : Fin ss.length → Bool} {D : ℝ}
    (hD : 0 ≤ D)
    (hR : ∀ i : Fin ss.length, (ss.get i).rail (choice i) ≤ (Real.pi / 2) * D)
    (hG : ∀ i : Fin (ss.length - 1),
      choice ⟨i.1, by omega⟩ ≠ choice ⟨i.1 + 1, by omega⟩ →
      (ss.get ⟨i.1, by omega⟩).gate ≤ Real.sqrt 2 * D) :
    price ss ≤ (ss.length : ℝ) * (Real.pi / 2 + Real.sqrt 2) * D := by
  have hG0 : 0 ≤ Real.sqrt 2 * D := mul_nonneg (Real.sqrt_nonneg 2) hD
  have h := price_le_coarse_N hG0 hR hG
  linarith

end CoarseBounds

section SanityChecks

/-- 单步且门费非负时，`price [s]` 精确等于两轨最小值。 -/
theorem price_singleton_eq (s : Step) (hg : 0 ≤ s.gate) :
    price [s] = min (s.rail true) (s.rail false) := by
  simp only [price, finish, advance, flat, zero_add]
  apply le_antisymm
  · exact min_le_min (min_le_left _ _) (min_le_left _ _)
  · refine le_min (le_min (min_le_left _ _) ?_) (le_min (min_le_right _ _) ?_)
    · simpa using le_trans (min_le_right (s.rail true) (s.rail false)) (by linarith : s.rail false ≤ s.rail false + s.gate)
    · simpa using le_trans (min_le_left (s.rail true) (s.rail false)) (by linarith : s.rail true ≤ s.rail true + s.gate)

/-- 两步换轨紧性示例：选轨 `[true, false]` 恰取到 `s.rail true + s.gate + t.rail false`，
    末步出口门 `t.gate = 100` 不被计入。 -/
theorem price_two_step_switch_exact :
    let s : Step := ⟨fun b => if b then 0 else 10, 1⟩
    let t : Step := ⟨fun b => if b then 10 else 0, 100⟩
    price [s, t] = routeCost [(s, true), (t, false)] ∧
      routeCost [(s, true), (t, false)] = 1 := by
  simp [price, finish, advance, flat, routeCost, switchGateSum, switches_cons_cons]
  norm_num

end SanityChecks

#print axioms finish_le_routeCost
#print axioms price_le_routeCost
#print axioms travel_of_route
#print axioms price_le_routeCost_zip
#print axioms price_le_sum_fn
#print axioms price_le_rail_sum_const
#print axioms price_le_coarse_sub_one
#print axioms price_le_coarse_sub_one_pos
#print axioms price_le_coarse_N
#print axioms price_le_coarse_N_of_all_gates
#print axioms price_le_coarse_N_of_min_rail
#print axioms price_le_section2_coarse
#print axioms price_le_section2_coarse_N
#print axioms price_singleton_eq
#print axioms price_two_step_switch_exact

end DT.Lean17O
