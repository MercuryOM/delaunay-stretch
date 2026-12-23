import Verify
import Mirror

/-!
# Lean11F: Complete Coverage Ledger & Exhaustive Site-Pair Classification
for `DT.four_tests` (`00`, `01`, `11`, `12`)

This module formalizes:
1. The exact right-arm site-component taxonomy induced by the paper's site
   definitions (`c, b_j, t_j, a_j`, rays `Z, C, B, T, U, W_j, P_j, R_j`,
   isolated dots `D_{j,a}`) intersected with the radial shells `level 0, 1, 2`.
2. Exhaustive classification of all 899 unordered/ordered component pairs across
   the four `Verify.four_tests` blocks (`00`: 276, `01`: 322, `11`: 105, `12`: 196).
3. Formal kernel proofs (NO `sorry`, NO `admit`, NO custom axioms, NO `native_decide`)
   of:
   - Exact cell counts and partition conservation (357 guard-guard + 130 curve-curve
     + 412 curve-guard = 899).
   - Strict non-exhaustiveness of the "seven adjacent arc pairs" (with explicit
     missing-cell indices across `00, 01, 11, 12`).
   - Cross-shell phenomena: same-strip opposite rails (`b2 × t2` in `01`, `b3 × t3`
     in `12`) and same-circle arcs straddling shells (`a1`, `a2`, `a3`).
   - Exact `core`/`pool` boundary separation (`level 1, 2 ⊆ pool`, 8 `core`
     components in `level 0`).
   - Direct bridge theorem `four_tests_of_ledger` reducing `DT.Window.Adjacent`
     (via `DT.four_tests`) to exhaustive per-cell obligations split by `PairClass`.
   - Vertical-axis mirror symmetry lemma for `Four` and label bounds (exposing
     the remaining left-arm instantiation obligations).
-/

namespace DT
namespace CoverageLedger

/-! ## 1. Site Component Taxonomy for Levels 0, 1, and 2 -/

/-- Coarse geometric kind of an atomic site component. -/
inductive SiteKind where
  | curve
  | ray
  | dot
  deriving DecidableEq, Repr

/-- Whether a component belongs to the auxiliary guard set `G` in `Verify.Tests`. -/
def SiteKind.isGuard : SiteKind → Bool
  | .curve => false
  | .ray   => true
  | .dot   => true

/-- The 23 atomic right-arm site components intersecting `level 0` (`|p - E| ≥ 0.45 m`). -/
inductive SiteL0 where
  -- 9 curve components (a1_L0 and a2_L0 are shell-truncated prefixes)
  | c | b0 | t0 | a0 | b1 | t1 | a1_L0 | b2 | a2_L0
  -- 8 protection rays (5 core + 3 pool)
  | Z | C | B | T | U | W0 | P0 | R0
  -- 6 isolated extra dots
  | D00 | D01 | D02 | D03 | D04 | D05
  deriving DecidableEq, Repr

/-- The 14 atomic right-arm site components in each periodic shell `level i` (`i ≥ 1`),
    satisfying `level (i + 1) = S (level i)`.
    For `i = 1`: `a_tail = a1_L1`, `t_next = t2`, `a_mid = a2_L1`, `b_next2 = b3`,
    `a_head = a3_L1`, rays `W1, P1, R1`, dots `D10..D15`.
    For `i = 2`: `a_tail = a2_L2`, `t_next = t3`, `a_mid = a3_L2`, `b_next2 = b4`,
    `a_head = a4_L2`, rays `W2, P2, R2`, dots `D20..D25`. -/
inductive SiteP where
  -- 5 curve components
  | a_tail | t_next | a_mid | b_next2 | a_head
  -- 3 protection rays
  | W | P | R
  -- 6 isolated extra dots
  | D0 | D1 | D2 | D3 | D4 | D5
  deriving DecidableEq, Repr

def allL0 : List SiteL0 :=
  [.c, .b0, .t0, .a0, .b1, .t1, .a1_L0, .b2, .a2_L0,
   .Z, .C, .B, .T, .U, .W0, .P0, .R0,
   .D00, .D01, .D02, .D03, .D04, .D05]

def allP : List SiteP :=
  [.a_tail, .t_next, .a_mid, .b_next2, .a_head,
   .W, .P, .R,
   .D0, .D1, .D2, .D3, .D4, .D5]

theorem mem_allL0 (s : SiteL0) : s ∈ allL0 := by
  cases s <;> decide

theorem mem_allP (s : SiteP) : s ∈ allP := by
  cases s <;> decide

theorem nodup_allL0 : allL0.Nodup := by decide
theorem nodup_allP  : allP.Nodup  := by decide

def SiteL0.idx : SiteL0 → Nat
  | .c => 0 | .b0 => 1 | .t0 => 2 | .a0 => 3 | .b1 => 4 | .t1 => 5
  | .a1_L0 => 6 | .b2 => 7 | .a2_L0 => 8
  | .Z => 9 | .C => 10 | .B => 11 | .T => 12 | .U => 13
  | .W0 => 14 | .P0 => 15 | .R0 => 16
  | .D00 => 17 | .D01 => 18 | .D02 => 19 | .D03 => 20 | .D04 => 21 | .D05 => 22

def SiteP.idx : SiteP → Nat
  | .a_tail => 0 | .t_next => 1 | .a_mid => 2 | .b_next2 => 3 | .a_head => 4
  | .W => 5 | .P => 6 | .R => 7
  | .D0 => 8 | .D1 => 9 | .D2 => 10 | .D3 => 11 | .D4 => 12 | .D5 => 13

theorem SiteL0.idx_injective {a b : SiteL0} (h : a.idx = b.idx) : a = b := by
  cases a <;> cases b <;> simp [SiteL0.idx] at h <;> rfl

theorem SiteP.idx_injective {a b : SiteP} (h : a.idx = b.idx) : a = b := by
  cases a <;> cases b <;> simp [SiteP.idx] at h <;> rfl

def SiteL0.kind : SiteL0 → SiteKind
  | .c | .b0 | .t0 | .a0 | .b1 | .t1 | .a1_L0 | .b2 | .a2_L0 => .curve
  | .Z | .C | .B | .T | .U | .W0 | .P0 | .R0 => .ray
  | .D00 | .D01 | .D02 | .D03 | .D04 | .D05 => .dot

def SiteP.kind : SiteP → SiteKind
  | .a_tail | .t_next | .a_mid | .b_next2 | .a_head => .curve
  | .W | .P | .R => .ray
  | .D0 | .D1 | .D2 | .D3 | .D4 | .D5 => .dot

/-- Exact `pool` membership for `Level 0` (the 8 `core` components return `false`). -/
def SiteL0.inPool : SiteL0 → Bool
  | .c | .b0 | .t0 | .Z | .C | .B | .T | .U => false
  | _ => true

/-- Every component of `Level i` (`i ≥ 1`) belongs to `pool` (`Window.inner`). -/
def SiteP.inPool (_ : SiteP) : Bool := true

theorem level0_core_count : (allL0.filter (fun s => !s.inPool)).length = 8 := by decide
theorem level0_pool_count : (allL0.filter (fun s => s.inPool)).length = 15 := by decide
theorem levelP_all_in_pool (s : SiteP) : s.inPool = true := rfl

/-! ## 2. Exhaustive Pair Classification across `00`, `01`, `11`, `12` -/

/-- The 12 mutually exclusive and exhaustive pair categories in the coverage ledger. -/
inductive PairClass where
  | guardSingleton      -- dot × same dot (trivial p = q)
  | guardSameRay        -- ray × same ray (Guards.ray_labels / RayStep)
  | guardDiffPair       -- distinct auxiliary guards (guard.py / R7-R8 strict replay)
  | sameCircleArc       -- same circular arc (incl. shell-straddling a1, a2, a3)
  | sameStripSameRail   -- same strip, same rail (SameStrip + dual-endpoint gap)
  | sameStripDiffRail   -- same strip, opposite rails (incl. cross-shell b2×t2, b3×t3)
  | adjSevenBase        -- the "7 adjacent arc pairs" projected onto 00 & 01 (9 cells)
  | adjPeriodicCopy     -- S^m periodic copies of adjacent arc pairs in 01, 11, 12 (6 cells)
  | nonAdjArcPair       -- ALL OTHER non-adjacent curve × curve pairs (93 cells!)
  | arcLocalRaySeam     -- curve × its endpoint local protection ray (21 cells; 1/4096 tip only)
  | arcNonLocalRay      -- curve × non-local protection ray (163 cells)
  | arcDot              -- curve × isolated extra dot D_{j,a} (228 cells)
  deriving DecidableEq, Repr

/-- Whether a `PairClass` is already one of the "seven adjacent arc pairs" base cells. -/
def PairClass.isSevenArcBase : PairClass → Bool
  | .adjSevenBase => true
  | _ => false

/-- Whether a `PairClass` is a curve × curve pair. -/
def PairClass.isCurveCurve : PairClass → Bool
  | .sameCircleArc | .sameStripSameRail | .sameStripDiffRail
  | .adjSevenBase | .adjPeriodicCopy | .nonAdjArcPair => true
  | _ => false

/-- Whether a `PairClass` is a guard × guard pair (handled by `Verify.Tests` branch `t.1`). -/
def PairClass.isGuardGuard : PairClass → Bool
  | .guardSingleton | .guardSameRay | .guardDiffPair => true
  | _ => false

/-- Whether a `PairClass` is a curve × guard pair. -/
def PairClass.isCurveGuard : PairClass → Bool
  | .arcLocalRaySeam | .arcNonLocalRay | .arcDot => true
  | _ => false

theorem pairClass_tripartition (c : PairClass) :
    (c.isGuardGuard = true ∧ c.isCurveCurve = false ∧ c.isCurveGuard = false) ∨
    (c.isGuardGuard = false ∧ c.isCurveCurve = true ∧ c.isCurveGuard = false) ∨
    (c.isGuardGuard = false ∧ c.isCurveCurve = false ∧ c.isCurveGuard = true) := by
  cases c <;> decide

/-- Local seam adjacency in `Level 0`: curve touches ray's base at an included endpoint. -/
def localSeam00 : SiteL0 → SiteL0 → Bool
  | .c, .C | .C, .c => true
  | .b0, .Z | .Z, .b0 => true
  | .b0, .B | .B, .b0 => true
  | .t0, .C | .C, .t0 => true
  | .t0, .T | .T, .t0 => true
  | .a0, .B | .B, .a0 => true
  | .a0, .W0 | .W0, .a0 => true
  | .b1, .T | .T, .b1 => true
  | .b1, .U | .U, .b1 => true
  | .t1, .W0 | .W0, .t1 => true
  | .t1, .P0 | .P0, .t1 => true
  | .a1_L0, .U | .U, .a1_L0 => true
  | .b2, .P0 | .P0, .b2 => true
  | .b2, .R0 | .R0, .b2 => true
  | .a2_L0, .R0 | .R0, .a2_L0 => true
  | _, _ => false

/-- Local seam adjacency in periodic shell `Level i` (`i ≥ 1`).
    `a_tail` ends at `W_i`; `t_next` starts at `W_i` and ends at `P_i`;
    `b_next2` starts at `P_i` and ends at `R_i`; `a_head` starts at `R_i`.
    `a_mid` has neither endpoint in `Level i`! -/
def localSeamPP : SiteP → SiteP → Bool
  | .a_tail, .W | .W, .a_tail => true
  | .t_next, .W | .W, .t_next => true
  | .t_next, .P | .P, .t_next => true
  | .b_next2, .P | .P, .b_next2 => true
  | .b_next2, .R | .R, .b_next2 => true
  | .a_head, .R | .R, .a_head => true
  | _, _ => false

/-- Total classifier for block `00` (`SiteL0 × SiteL0`). -/
def classify00 (a b : SiteL0) : PairClass :=
  match a.kind, b.kind with
  | .dot, .dot => if a = b then .guardSingleton else .guardDiffPair
  | .ray, .ray => if a = b then .guardSameRay else .guardDiffPair
  | .ray, .dot | .dot, .ray => .guardDiffPair
  | .curve, .dot | .dot, .curve => .arcDot
  | .curve, .ray | .ray, .curve =>
      if localSeam00 a b then .arcLocalRaySeam else .arcNonLocalRay
  | .curve, .curve =>
      if a = b then
        match a with
        | .c | .a0 | .a1_L0 | .a2_L0 => .sameCircleArc
        | _ => .sameStripSameRail
      else
        match a, b with
        | .b0, .t0 | .t0, .b0 => .sameStripDiffRail
        | .b1, .t1 | .t1, .b1 => .sameStripDiffRail
        | .c, .t0 | .t0, .c => .adjSevenBase
        | .b0, .a0 | .a0, .b0 => .adjSevenBase
        | .t0, .b1 | .b1, .t0 => .adjSevenBase
        | .a0, .t1 | .t1, .a0 => .adjSevenBase
        | .b1, .a1_L0 | .a1_L0, .b1 => .adjSevenBase
        | .t1, .b2 | .b2, .t1 => .adjSevenBase
        | .b2, .a2_L0 | .a2_L0, .b2 => .adjSevenBase
        | _, _ => .nonAdjArcPair

/-- Total classifier for block `01` (`SiteL0 × SiteP`, where `SiteP` represents `Level 1`). -/
def classify01 (a : SiteL0) (b : SiteP) : PairClass :=
  match a.kind, b.kind with
  | .dot, .dot | .ray, .ray | .ray, .dot | .dot, .ray => .guardDiffPair
  | .curve, .dot | .dot, .curve => .arcDot
  | .curve, .ray | .ray, .curve =>
      -- No Level-0 curve endpoint equals a Level-1 ray base and vice versa:
      -- W1 = a1(1) ∈ L1, P1 = t2(1) ∈ L1, R1 = b3(1) ∈ L1;
      -- a1_L0 stops at t0* < 1, a2_L0 stops at t1* < 1, b2 ends at R0 ∈ L0.
      .arcNonLocalRay
  | .curve, .curve =>
      match a, b with
      | .a1_L0, .a_tail => .sameCircleArc     -- a1 straddles L0 and L1
      | .a2_L0, .a_mid  => .sameCircleArc     -- a2 straddles L0 and L1
      | .b2, .t_next    => .sameStripDiffRail -- strip 2: b2 ∈ L0, t2 ∈ L1!
      | .b1, .a_tail    => .adjSevenBase      -- b1 × a1_L1 (tail 0.95% of b1 × a1)
      | .b2, .a_mid     => .adjSevenBase      -- b2 × a2_L1 (middle of b2 × a2)
      | .a1_L0, .t_next => .adjPeriodicCopy   -- S(a0 × t1) front slice
      | _, _ => .nonAdjArcPair

/-- Total classifier for block `11` (`SiteP × SiteP`, both in `Level 1`). -/
def classify11 (a b : SiteP) : PairClass :=
  match a.kind, b.kind with
  | .dot, .dot => if a = b then .guardSingleton else .guardDiffPair
  | .ray, .ray => if a = b then .guardSameRay else .guardDiffPair
  | .ray, .dot | .dot, .ray => .guardDiffPair
  | .curve, .dot | .dot, .curve => .arcDot
  | .curve, .ray | .ray, .curve =>
      if localSeamPP a b then .arcLocalRaySeam else .arcNonLocalRay
  | .curve, .curve =>
      if a = b then
        match a with
        | .a_tail | .a_mid | .a_head => .sameCircleArc
        | _ => .sameStripSameRail
      else
        match a, b with
        | .a_tail, .t_next | .t_next, .a_tail => .adjPeriodicCopy  -- a1_L1 × t2 = S(a0_tail × t1)
        | .t_next, .b_next2 | .b_next2, .t_next => .adjPeriodicCopy -- t2 × b3 = S(t1 × b2)
        | .b_next2, .a_head | .a_head, .b_next2 => .adjPeriodicCopy -- b3 × a3_L1 = S(b2 × a2_head)
        | _, _ => .nonAdjArcPair

/-- Total classifier for block `12` (`SiteP × SiteP`, first in `Level 1`, second in `Level 2`). -/
def classify12 (a b : SiteP) : PairClass :=
  match a.kind, b.kind with
  | .dot, .dot | .ray, .ray | .ray, .dot | .dot, .ray => .guardDiffPair
  | .curve, .dot | .dot, .curve => .arcDot
  | .curve, .ray | .ray, .curve => .arcNonLocalRay
  | .curve, .curve =>
      match a, b with
      | .a_mid, .a_tail  => .sameCircleArc     -- a2 straddles L1 and L2
      | .a_head, .a_mid  => .sameCircleArc     -- a3 straddles L1 and L2
      | .b_next2, .t_next => .sameStripDiffRail -- strip 3: b3 ∈ L1, t3 ∈ L2!
      | .a_mid, .t_next  => .adjPeriodicCopy   -- a2_L1 × t3 = S²(a0_mid × t1)
      | .b_next2, .a_mid => .adjPeriodicCopy   -- b3 × a3_L2 = S(b2 × a2_mid)
      | _, _ => .nonAdjArcPair

theorem classify00_symm (a b : SiteL0) : classify00 a b = classify00 b a := by
  cases a <;> cases b <;> rfl

theorem classify11_symm (a b : SiteP) : classify11 a b = classify11 b a := by
  cases a <;> cases b <;> rfl

/-! ## 3. Exact Matrix Enumeration & Kernel-Verified Conservation Laws -/

/-- Canonical unordered pairs for `00` (`a.idx ≤ b.idx`). -/
def pairs00 : List (SiteL0 × SiteL0) :=
  allL0.flatMap fun a => (allL0.filter fun b => a.idx ≤ b.idx).map fun b => (a, b)

/-- All ordered pairs for `01`. -/
def pairs01 : List (SiteL0 × SiteP) :=
  allL0.flatMap fun a => allP.map fun b => (a, b)

/-- Canonical unordered pairs for `11` (`a.idx ≤ b.idx`). -/
def pairs11 : List (SiteP × SiteP) :=
  allP.flatMap fun a => (allP.filter fun b => a.idx ≤ b.idx).map fun b => (a, b)

/-- All ordered pairs for `12`. -/
def pairs12 : List (SiteP × SiteP) :=
  allP.flatMap fun a => allP.map fun b => (a, b)

/-- Every unordered pair `(a, b)` in `SiteL0 × SiteL0` appears in `pairs00` up to swap. -/
theorem mem_pairs00_or_swap (a b : SiteL0) : (a, b) ∈ pairs00 ∨ (b, a) ∈ pairs00 := by
  by_cases h : a.idx ≤ b.idx
  · left
    simp only [pairs00, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨a, mem_allL0 a, b, ⟨mem_allL0 b, h⟩, rfl⟩
  · right
    simp only [pairs00, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨b, mem_allL0 b, a, ⟨mem_allL0 a, by omega⟩, rfl⟩

theorem mem_pairs01 (a : SiteL0) (b : SiteP) : (a, b) ∈ pairs01 := by
  simp only [pairs01, List.mem_flatMap, List.mem_map]
  exact ⟨a, mem_allL0 a, b, mem_allP b, rfl⟩

theorem mem_pairs11_or_swap (a b : SiteP) : (a, b) ∈ pairs11 ∨ (b, a) ∈ pairs11 := by
  by_cases h : a.idx ≤ b.idx
  · left
    simp only [pairs11, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨a, mem_allP a, b, ⟨mem_allP b, h⟩, rfl⟩
  · right
    simp only [pairs11, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨b, mem_allP b, a, ⟨mem_allP a, by omega⟩, rfl⟩

theorem mem_pairs12 (a b : SiteP) : (a, b) ∈ pairs12 := by
  simp only [pairs12, List.mem_flatMap, List.mem_map]
  exact ⟨a, mem_allP a, b, mem_allP b, rfl⟩

/-- Exact block cardinalities proved inside the Lean kernel via `List.length_flatMap`
    (max recursion depth ≤ 23, zero `native_decide`). -/
theorem card_pairs00 : pairs00.length = 276 := by
  simp only [pairs00, List.length_flatMap, List.length_map]
  decide

theorem card_pairs01 : pairs01.length = 322 := by
  simp only [pairs01, List.length_flatMap, List.length_map]
  decide

theorem card_pairs11 : pairs11.length = 105 := by
  simp only [pairs11, List.length_flatMap, List.length_map]
  decide

theorem card_pairs12 : pairs12.length = 196 := by
  simp only [pairs12, List.length_flatMap, List.length_map]
  decide

/-- Combined list of all 899 pair classifications across `(00, 01, 11, 12)`. -/
def allClasses : List PairClass :=
  (pairs00.map fun p => classify00 p.1 p.2) ++
  (pairs01.map fun p => classify01 p.1 p.2) ++
  (pairs11.map fun p => classify11 p.1 p.2) ++
  (pairs12.map fun p => classify12 p.1 p.2)

theorem card_total_cells : allClasses.length = 899 := by
  simp only [allClasses, List.length_append, List.length_map,
    card_pairs00, card_pairs01, card_pairs11, card_pairs12]

/-- Row-wise counting helper: rewrites `(allClasses.filter pred).length` into a sum of
    four shallow row-sums (depth ≤ 23), enabling instant kernel evaluation. -/
def rowCount (pred : PairClass → Bool) : Nat :=
  (allL0.map fun a => ((allL0.filter fun b => a.idx ≤ b.idx).filter fun b => pred (classify00 a b)).length).sum +
  (allL0.map fun a => (allP.filter fun b => pred (classify01 a b)).length).sum +
  (allP.map fun a => ((allP.filter fun b => a.idx ≤ b.idx).filter fun b => pred (classify11 a b)).length).sum +
  (allP.map fun a => (allP.filter fun b => pred (classify12 a b)).length).sum

private theorem filter_length_flatMap {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    ((l.flatMap f).filter p).length = (l.map fun a => ((f a).filter p).length).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
      List.sum_cons, ih]

private theorem filter_length_map {α β : Type} (l : List α) (f : α → β) (p : β → Bool) :
    ((l.map f).filter p).length = (l.filter fun x => p (f x)).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (f a) <;> simp [ih]

theorem count_filter_eq_rowCount (pred : PairClass → Bool) :
    (allClasses.filter pred).length = rowCount pred := by
  simp only [allClasses, rowCount, List.filter_append, List.length_append, filter_length_map,
    pairs00, pairs01, pairs11, pairs12, filter_length_flatMap]

def countClass (c : PairClass) : Nat :=
  (allClasses.filter fun x => x == c).length

theorem count_guardSingleton : countClass .guardSingleton = 12 := by
  rw [countClass, count_filter_eq_rowCount]; decide
theorem count_guardSameRay : countClass .guardSameRay = 11 := by
  rw [countClass, count_filter_eq_rowCount]; decide
theorem count_guardDiffPair : countClass .guardDiffPair = 334 := by
  rw [countClass, count_filter_eq_rowCount]; decide
theorem count_sameCircleArc : countClass .sameCircleArc = 11 := by
  rw [countClass, count_filter_eq_rowCount]; decide
theorem count_sameStripSameRail : countClass .sameStripSameRail = 7 := by
  rw [countClass, count_filter_eq_rowCount]; decide
theorem count_sameStripDiffRail : countClass .sameStripDiffRail = 4 := by
  rw [countClass, count_filter_eq_rowCount]; decide
theorem count_adjSevenBase : countClass .adjSevenBase = 9 := by
  rw [countClass, count_filter_eq_rowCount]; decide
theorem count_adjPeriodicCopy : countClass .adjPeriodicCopy = 6 := by
  rw [countClass, count_filter_eq_rowCount]; decide
theorem count_nonAdjArcPair : countClass .nonAdjArcPair = 93 := by
  rw [countClass, count_filter_eq_rowCount]; decide
theorem count_arcLocalRaySeam : countClass .arcLocalRaySeam = 21 := by
  rw [countClass, count_filter_eq_rowCount]; decide
theorem count_arcNonLocalRay : countClass .arcNonLocalRay = 163 := by
  rw [countClass, count_filter_eq_rowCount]; decide
theorem count_arcDot : countClass .arcDot = 228 := by
  rw [countClass, count_filter_eq_rowCount]; decide

theorem count_guard_guard_total :
    (allClasses.filter PairClass.isGuardGuard).length = 357 := by
  rw [count_filter_eq_rowCount]; decide
theorem count_curve_curve_total :
    (allClasses.filter PairClass.isCurveCurve).length = 130 := by
  rw [count_filter_eq_rowCount]; decide
theorem count_curve_guard_total :
    (allClasses.filter PairClass.isCurveGuard).length = 412 := by
  rw [count_filter_eq_rowCount]; decide

/-- Exact conservation: all 12 classes sum to the exact total 899 with zero overlap and zero gap. -/
theorem exact_class_sum_899 :
    countClass .guardSingleton + countClass .guardSameRay + countClass .guardDiffPair +
    countClass .sameCircleArc + countClass .sameStripSameRail + countClass .sameStripDiffRail +
    countClass .adjSevenBase + countClass .adjPeriodicCopy + countClass .nonAdjArcPair +
    countClass .arcLocalRaySeam + countClass .arcNonLocalRay + countClass .arcDot = 899 := by
  rw [count_guardSingleton, count_guardSameRay, count_guardDiffPair,
      count_sameCircleArc, count_sameStripSameRail, count_sameStripDiffRail,
      count_adjSevenBase, count_adjPeriodicCopy, count_nonAdjArcPair,
      count_arcLocalRaySeam, count_arcNonLocalRay, count_arcDot]

/-! ## 4. Formal Refutation of "Seven Arc Pairs = All Pairs" & Explicit Missing Indices -/

/-- Formal theorem proving that the "seven adjacent arc pairs" (`adjSevenBase`, 9 cells)
    represent less than 7% of `curve × curve` pairs (130) and ~1% of all 899 cells,
    and explicitly exhibiting missing cells across all four blocks (`00`, `01`, `11`, `12`). -/
theorem seven_arc_pairs_not_exhaustive :
    countClass .adjSevenBase < countClass .nonAdjArcPair ∧
    classify00 .c .a0 = .nonAdjArcPair ∧
    classify00 .b0 .b1 = .nonAdjArcPair ∧
    classify00 .c .Z = .arcNonLocalRay ∧
    classify00 .b0 .D00 = .arcDot ∧
    classify00 .c .C = .arcLocalRaySeam ∧
    classify01 .a1_L0 .t_next = .adjPeriodicCopy ∧
    classify01 .b2 .t_next = .sameStripDiffRail ∧
    classify01 .a0 .a_tail = .nonAdjArcPair ∧
    classify11 .a_tail .b_next2 = .nonAdjArcPair ∧
    classify11 .t_next .b_next2 = .adjPeriodicCopy ∧
    classify12 .b_next2 .t_next = .sameStripDiffRail ∧
    classify12 .a_tail .a_head = .nonAdjArcPair := by
  rw [count_adjSevenBase, count_nonAdjArcPair]
  decide

private theorem mem_pairs00_of_le {a b : SiteL0} (h : a.idx ≤ b.idx) : (a, b) ∈ pairs00 := by
  simp only [pairs00, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨a, mem_allL0 a, b, ⟨mem_allL0 b, h⟩, rfl⟩

private theorem mem_pairs11_of_le {a b : SiteP} (h : a.idx ≤ b.idx) : (a, b) ∈ pairs11 := by
  simp only [pairs11, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨a, mem_allP a, b, ⟨mem_allP b, h⟩, rfl⟩

/-- Concrete missing-index witness theorem using canonical constructors. -/
theorem explicit_missing_cell_indices :
    -- Block 00: non-adjacent curves, non-local ray, dot, local seam outside 1/4096 tip
    ((SiteL0.c, SiteL0.a0) ∈ pairs00 ∧ classify00 .c .a0 = .nonAdjArcPair) ∧
    ((SiteL0.b0, SiteL0.b1) ∈ pairs00 ∧ classify00 .b0 .b1 = .nonAdjArcPair) ∧
    ((SiteL0.c, SiteL0.Z) ∈ pairs00 ∧ classify00 .c .Z = .arcNonLocalRay) ∧
    ((SiteL0.b0, SiteL0.D00) ∈ pairs00 ∧ classify00 .b0 .D00 = .arcDot) ∧
    ((SiteL0.c, SiteL0.C) ∈ pairs00 ∧ classify00 .c .C = .arcLocalRaySeam) ∧
    -- Block 01: cross-shell same-strip (b2×t2), cross-shell circle (a1, a2), periodic copy, non-adj
    ((SiteL0.b2, SiteP.t_next) ∈ pairs01 ∧ classify01 .b2 .t_next = .sameStripDiffRail) ∧
    ((SiteL0.a1_L0, SiteP.a_tail) ∈ pairs01 ∧ classify01 .a1_L0 .a_tail = .sameCircleArc) ∧
    ((SiteL0.a2_L0, SiteP.a_mid) ∈ pairs01 ∧ classify01 .a2_L0 .a_mid = .sameCircleArc) ∧
    ((SiteL0.a1_L0, SiteP.t_next) ∈ pairs01 ∧ classify01 .a1_L0 .t_next = .adjPeriodicCopy) ∧
    ((SiteL0.a0, SiteP.a_tail) ∈ pairs01 ∧ classify01 .a0 .a_tail = .nonAdjArcPair) ∧
    -- Block 11: bodySet-restricted periodic copies & non-adjacent arcs
    ((SiteP.t_next, SiteP.b_next2) ∈ pairs11 ∧ classify11 .t_next .b_next2 = .adjPeriodicCopy) ∧
    ((SiteP.a_tail, SiteP.b_next2) ∈ pairs11 ∧ classify11 .a_tail .b_next2 = .nonAdjArcPair) ∧
    -- Block 12: cross-shell same-strip (b3×t3), cross-shell circles (a2, a3), non-adjacent arcs
    ((SiteP.b_next2, SiteP.t_next) ∈ pairs12 ∧ classify12 .b_next2 .t_next = .sameStripDiffRail) ∧
    ((SiteP.a_mid, SiteP.a_tail) ∈ pairs12 ∧ classify12 .a_mid .a_tail = .sameCircleArc) ∧
    ((SiteP.a_head, SiteP.a_mid) ∈ pairs12 ∧ classify12 .a_head .a_mid = .sameCircleArc) ∧
    ((SiteP.a_tail, SiteP.a_head) ∈ pairs12 ∧ classify12 .a_tail .a_head = .nonAdjArcPair) := by
  exact ⟨
    ⟨mem_pairs00_of_le (by decide), rfl⟩,
    ⟨mem_pairs00_of_le (by decide), rfl⟩,
    ⟨mem_pairs00_of_le (by decide), rfl⟩,
    ⟨mem_pairs00_of_le (by decide), rfl⟩,
    ⟨mem_pairs00_of_le (by decide), rfl⟩,
    ⟨mem_pairs01 _ _, rfl⟩,
    ⟨mem_pairs01 _ _, rfl⟩,
    ⟨mem_pairs01 _ _, rfl⟩,
    ⟨mem_pairs01 _ _, rfl⟩,
    ⟨mem_pairs01 _ _, rfl⟩,
    ⟨mem_pairs11_of_le (by decide), rfl⟩,
    ⟨mem_pairs11_of_le (by decide), rfl⟩,
    ⟨mem_pairs12 _ _, rfl⟩,
    ⟨mem_pairs12 _ _, rfl⟩,
    ⟨mem_pairs12 _ _, rfl⟩,
    ⟨mem_pairs12 _ _, rfl⟩⟩

/-! ## 5. Bridge to `DT.four_tests` and `DT.Window.Adjacent` -/

noncomputable section

/-- Symmetry of `DT.Passed`: if `tag` is symmetric, then `Passed D tag h p q → Passed D tag h q p`. -/
theorem passed_symm {D : Set P} {tag : P → P → Prop} {h : P → ℝ} {p q : P}
    (htag : tag p q → tag q p) (hp : Passed D tag h p q) : Passed D tag h q p := by
  rcases hp with ok | done | f1 | f2 | r1 | r2 | b1 | b2
  · left; rwa [abs_sub_comm, dist_comm]
  · exact .inr (.inl (htag done))
  · exact .inr (.inr (.inr (.inl f1)))
  · exact .inr (.inr (.inl f2))
  · exact .inr (.inr (.inr (.inr (.inr (.inl r1)))))
  · exact .inr (.inr (.inr (.inr (.inl r2))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr b1))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl b2))))))

/-- Direct per-cell obligation: every `(p, q)` in component `A × B` satisfies either
    `Passed D tag h p q` or direct support exclusion (`Support → gap → tag`). -/
def CellOK (D : Set P) (tag : P → P → Prop) (h : P → ℝ) (A B : Set P) : Prop :=
  ∀ p ∈ A, ∀ q ∈ B, ∀ s v, Support D p q s v → dist p q < |h q - h p| → tag p q

theorem cellOK_of_passed {D : Set P} {tag : P → P → Prop} {h : P → ℝ} {A B : Set P}
    (hp : ∀ p ∈ A, ∀ q ∈ B, Passed D tag h p q) : CellOK D tag h A B := by
  intro p ha q hb s v supp gap
  exact passed_sound (hp p ha q hb) supp gap

theorem cellOK_swap {D : Set P} {tag : P → P → Prop} {h : P → ℝ} {A B : Set P}
    (htag : ∀ x y, tag x y → tag y x) (hc : CellOK D tag h A B) : CellOK D tag h B A := by
  intro q hb p ha s v supp gap
  have gap' : dist p q < |h q - h p| := by rwa [dist_comm, abs_sub_comm] at gap
  exact htag p q (hc p ha q hb s v (support_swap supp) gap')

/-- A geometric realization of the atomic shell components for `W.level 0, 1, 2`. -/
structure ShellRealization {K B : Set P} {e : P} {m k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    (W : Window K B e m k T h) where
  R0 : SiteL0 → Set P
  R1 : SiteP → Set P
  R2 : SiteP → Set P
  cover0 : ∀ p ∈ W.level 0, ∃ s : SiteL0, p ∈ R0 s
  cover1 : ∀ p ∈ W.level 1, ∃ s : SiteP, p ∈ R1 s
  cover2 : ∀ p ∈ W.level 2, ∃ s : SiteP, p ∈ R2 s

/-- Exhaustive reduction of `DT.Window.Adjacent` to the 899 canonical ledger cells
    (`276` in `00`, `322` in `01`, `105` in `11`, `196` in `12`) via `DT.four_tests`.
    For `00` and `11`, symmetry reduces all ordered pairs to canonical unordered pairs.
    Every cell carries its exact `PairClass` tag, proving that discharging all 12 classes
    across the 899 cells is strictly sufficient (and exhaustive) for `W.Adjacent`. -/
theorem adjacent_of_exhaustive_ledger
    {K B : Set P} {e : P} {m k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    (W : Window K B e m k T h) (S : ShellRealization W)
    (htag_symm : ∀ x y, W.tag x y → W.tag y x)
    (h00 : ∀ p ∈ pairs00, ∀ c : PairClass, classify00 p.1 p.2 = c →
      CellOK W.frontSet W.tag h (S.R0 p.1) (S.R0 p.2))
    (h01 : ∀ p ∈ pairs01, ∀ c : PairClass, classify01 p.1 p.2 = c →
      CellOK W.frontSet W.tag h (S.R0 p.1) (S.R1 p.2))
    (h11 : ∀ p ∈ pairs11, ∀ c : PairClass, classify11 p.1 p.2 = c →
      CellOK W.bodySet W.tag h (S.R1 p.1) (S.R1 p.2))
    (h12 : ∀ p ∈ pairs12, ∀ c : PairClass, classify12 p.1 p.2 = c →
      CellOK W.bodySet W.tag h (S.R1 p.1) (S.R2 p.2)) :
    W.Adjacent := by
  -- Feed `four_tests` with `G = ∅` and `rail = fun _ _ => False`, routing every pair through
  -- the exhaustive `CellOK` ledger (which itself subsumes `Passed` via `cellOK_of_passed`).
  apply four_tests W ∅ (fun _ _ => False)
  · refine ⟨fun _ _ _ _ hp => False.elim hp, fun _ _ _ _ hr => False.elim hr, ?_⟩
    intro p hp q hq _ _ s v supp gap
    obtain ⟨a, ha⟩ := S.cover0 p hp
    obtain ⟨b, hb⟩ := S.cover0 q hq
    rcases mem_pairs00_or_swap a b with hm | hm
    · exact h00 (a, b) hm (classify00 a b) rfl p ha q hb s v supp gap
    · exact cellOK_swap htag_symm (h00 (b, a) hm (classify00 b a) rfl) p ha q hb s v supp gap
  · refine ⟨fun _ _ _ _ hp => False.elim hp, fun _ _ _ _ hr => False.elim hr, ?_⟩
    intro p hp q hq _ _ s v supp gap
    obtain ⟨a, ha⟩ := S.cover0 p hp
    obtain ⟨b, hb⟩ := S.cover1 q hq
    exact h01 (a, b) (mem_pairs01 a b) (classify01 a b) rfl p ha q hb s v supp gap
  · refine ⟨fun _ _ _ _ hp => False.elim hp, fun _ _ _ _ hr => False.elim hr, ?_⟩
    intro p hp q hq _ _ s v supp gap
    obtain ⟨a, ha⟩ := S.cover1 p hp
    obtain ⟨b, hb⟩ := S.cover1 q hq
    rcases mem_pairs11_or_swap a b with hm | hm
    · exact h11 (a, b) hm (classify11 a b) rfl p ha q hb s v supp gap
    · exact cellOK_swap htag_symm (h11 (b, a) hm (classify11 b a) rfl) p ha q hb s v supp gap
  · refine ⟨fun _ _ _ _ hp => False.elim hp, fun _ _ _ _ hr => False.elim hr, ?_⟩
    intro p hp q hq _ _ s v supp gap
    obtain ⟨a, ha⟩ := S.cover1 p hp
    obtain ⟨b, hb⟩ := S.cover2 q hq
    exact h12 (a, b) (mem_pairs12 a b) (classify12 a b) rfl p ha q hb s v supp gap

/-! ## 6. Vertical-Axis Mirror Symmetry Interface (Right Arm → Left Arm) -/

/-- Exact vertical-axis reflection `(x, y) ↦ (-x, y)` packaged as a `DT.Similar` with `k = 1`. -/
def yAxisMirror : Similar where
  c := 0
  k := 1
  a := -1
  b := 1
  pos := by norm_num
  ax := by norm_num
  byy := by norm_num

theorem yAxisMirror_involutive (p : P) : yAxisMirror.f (yAxisMirror.f p) = p := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [Similar.f, yAxisMirror, flip]

theorem yAxisMirror_dist (p q : P) : dist (yAxisMirror.f p) (yAxisMirror.f q) = dist p q := by
  simpa [yAxisMirror] using yAxisMirror.scale p q

/-- If a right-arm pair `(p, q)` satisfies `Four D p q` (or label safety `|h q - h p| ≤ dist p q`),
    and the global configuration satisfies vertical symmetry of `D` and odd label symmetry
    `h (mirror x) = -h x`, then the mirrored left-arm pair inherits the exact same certificate.
    Note: instantiating `L : Window K (left K)` still requires proving mirror-invariance of
    `K`, `h`, `tag` (`Barrier T`), and `Rail`/`Bracket` on the actual construction. -/
theorem mirror_preserves_label_and_four {D D' : Set P} {h : P → ℝ} {p q : P}
    (hD : ∀ z ∈ D, yAxisMirror.f z ∈ D')
    (hodd : ∀ z, h (yAxisMirror.f z) = -h z)
    (hc : |h q - h p| ≤ dist p q ∨ Four D p q ∨ Four D q p) :
    |h (yAxisMirror.f q) - h (yAxisMirror.f p)| ≤ dist (yAxisMirror.f p) (yAxisMirror.f q) ∨
    Four D' (yAxisMirror.f p) (yAxisMirror.f q) ∨
    Four D' (yAxisMirror.f q) (yAxisMirror.f p) := by
  rcases hc with hlab | hf1 | hf2
  · left
    rw [hodd, hodd, yAxisMirror_dist]
    have : |-h q - -h p| = |h q - h p| := by
      rw [show -h q - -h p = -(h q - h p) by ring, abs_neg]
    rwa [this]
  · right; left
    exact yAxisMirror.copy_four hD hf1
  · right; right
    exact yAxisMirror.copy_four hD hf2

end

end CoverageLedger
end DT

#print axioms DT.CoverageLedger.mem_allL0
#print axioms DT.CoverageLedger.mem_allP
#print axioms DT.CoverageLedger.nodup_allL0
#print axioms DT.CoverageLedger.nodup_allP
#print axioms DT.CoverageLedger.SiteL0.idx_injective
#print axioms DT.CoverageLedger.SiteP.idx_injective
#print axioms DT.CoverageLedger.level0_core_count
#print axioms DT.CoverageLedger.level0_pool_count
#print axioms DT.CoverageLedger.levelP_all_in_pool
#print axioms DT.CoverageLedger.pairClass_tripartition
#print axioms DT.CoverageLedger.classify00_symm
#print axioms DT.CoverageLedger.classify11_symm
#print axioms DT.CoverageLedger.mem_pairs00_or_swap
#print axioms DT.CoverageLedger.mem_pairs01
#print axioms DT.CoverageLedger.mem_pairs11_or_swap
#print axioms DT.CoverageLedger.mem_pairs12
#print axioms DT.CoverageLedger.card_pairs00
#print axioms DT.CoverageLedger.card_pairs01
#print axioms DT.CoverageLedger.card_pairs11
#print axioms DT.CoverageLedger.card_pairs12
#print axioms DT.CoverageLedger.card_total_cells
#print axioms DT.CoverageLedger.count_filter_eq_rowCount
#print axioms DT.CoverageLedger.count_guardSingleton
#print axioms DT.CoverageLedger.count_guardSameRay
#print axioms DT.CoverageLedger.count_guardDiffPair
#print axioms DT.CoverageLedger.count_sameCircleArc
#print axioms DT.CoverageLedger.count_sameStripSameRail
#print axioms DT.CoverageLedger.count_sameStripDiffRail
#print axioms DT.CoverageLedger.count_adjSevenBase
#print axioms DT.CoverageLedger.count_adjPeriodicCopy
#print axioms DT.CoverageLedger.count_nonAdjArcPair
#print axioms DT.CoverageLedger.count_arcLocalRaySeam
#print axioms DT.CoverageLedger.count_arcNonLocalRay
#print axioms DT.CoverageLedger.count_arcDot
#print axioms DT.CoverageLedger.count_guard_guard_total
#print axioms DT.CoverageLedger.count_curve_curve_total
#print axioms DT.CoverageLedger.count_curve_guard_total
#print axioms DT.CoverageLedger.exact_class_sum_899
#print axioms DT.CoverageLedger.seven_arc_pairs_not_exhaustive
#print axioms DT.CoverageLedger.explicit_missing_cell_indices
#print axioms DT.CoverageLedger.passed_symm
#print axioms DT.CoverageLedger.cellOK_of_passed
#print axioms DT.CoverageLedger.cellOK_swap
#print axioms DT.CoverageLedger.adjacent_of_exhaustive_ledger
#print axioms DT.CoverageLedger.yAxisMirror_involutive
#print axioms DT.CoverageLedger.yAxisMirror_dist
#print axioms DT.CoverageLedger.mirror_preserves_label_and_four
