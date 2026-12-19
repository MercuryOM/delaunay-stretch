import Padding
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Real
namespace DT.Ladder
noncomputable section

structure Port where
  pt : Bool → P
  lab : Pair
  pay : ∀ i j, lab i ≤ lab j + dist (pt i) (pt j)

def Mark (p : Port) (i : Bool) :=
  p.pt i 1 = 0 ∧ ∀ j, p.pt j 1 = 0 → p.pt i 0 ≤ p.pt j 0

def OpenPort (p : Port) := ∀ i, p.pt i 1 ≠ 0

theorem pick (p : Port) : OpenPort p ∨ ∃ i, Mark p i := by
  by_cases a : p.pt true 1 = 0
  · by_cases b : p.pt false 1 = 0
    · rcases le_total (p.pt true 0) (p.pt false 0) with h|h
      · exact .inr ⟨true,a,by intro j _;cases j;exact h; exact le_rfl⟩
      · exact .inr ⟨false,b,by intro j _;cases j;exact le_rfl;exact h⟩
    · exact .inr ⟨true,a,by intro j hj; cases j;exact (b hj).elim;exact le_rfl⟩
  by_cases b : p.pt false 1 = 0
  · exact .inr ⟨false,b,by intro j hj;cases j;exact le_rfl;exact (a hj).elim⟩
  exact .inl (by intro j;cases j;exact b;exact a)

-- Distances from L to input, input to output, and output to R
-- are measured in cyclic order along each of the two rails.
structure Cell (p q : Port) where
  L : P
  R : P
  l0 : L 1 = 0
  r0 : R 1 = 0
  lr : L 0 ≤ R 0
  a : Pair
  b : Pair
  c : Pair
  ha : ∀ i, 0 ≤ a i
  hb : ∀ i, 0 ≤ b i
  hc : ∀ i, 0 ≤ c i
  lead : ∀ i, dist L (p.pt i) ≤ a i
  arc : ∀ i, dist (p.pt i) (q.pt i) ≤ b i
  trail : ∀ i, dist R (q.pt i) ≤ c i
  first : ∀ i, p.pt i 1 = 0 → a i = 0 ∨ b i+c i=0
  last : ∀ i, q.pt i 1 = 0 → a i+b i=0 ∨ c i=0
  forward : ∀ i, q.lab i ≤ p.lab i+b i
  short : ∃ (i : Bool) (r t : ℝ), 0 ≤ r ∧ 0 ≤ t ∧ t ≤ π/2 ∧
    a i+b i+c i=2*r*t ∧ R 0-L 0=2*r*sin t

namespace Cell
variable {p q : Port} (d : Cell p q) {i j : Bool}

theorem start_point (k : Bool) (a : d.a k=0) : p.pt k = d.L := by
  apply (dist_le_zero.mp _).symm
  linarith [d.lead k]
theorem finish_point (k : Bool) (a : d.c k=0) : q.pt k = d.R := by
  apply (dist_le_zero.mp _).symm
  linarith [d.trail k]
theorem still (k : Bool) (b : d.b k=0) : p.pt k = q.pt k :=
  dist_le_zero.mp (by linarith [d.arc k])

theorem left_or_right (m : Mark p i) : p.pt i = d.L ∨ p.pt i = d.R := by
  rcases d.first i m.1 with a|z
  · exact .inl (d.start_point i a)
  · have f := d.still i (by linarith [d.hb i,d.hc i])
    exact .inr (f.trans (d.finish_point i (by linarith [d.hb i,d.hc i])))

theorem right_or_left (m : Mark q j) : q.pt j = d.R ∨ q.pt j = d.L := by
  rcases d.last j m.1 with a|z
  · have f := d.still j (by linarith [d.ha j,d.hb j])
    exact .inr (f.symm.trans (d.start_point j (by linarith [d.ha j,d.hb j])))
  · exact .inl (d.finish_point j z)

theorem first_of_open (m : Mark p i) (o : OpenPort q) : p.pt i = d.L := by
  rcases d.first i m.1 with a|z
  · exact d.start_point i a
  · exact (o i (by rw [← d.still i (by linarith [d.hb i,d.hc i])];exact m.1)).elim

theorem last_of_open (m : Mark q j) (o : OpenPort p) : q.pt j = d.R := by
  rcases d.last j m.1 with a|z
  · exact (o j (by rw [d.still j (by linarith [d.ha j,d.hb j])];exact m.1)).elim
  · exact d.finish_point j z

theorem short_arc : ∃ k, d.a k+d.b k+d.c k ≤ π/2*(d.R 0-d.L 0) := by
  obtain ⟨k,r,t,hr,ht,bd,len,chord⟩ := d.short
  refine ⟨k,?_⟩
  rw [len,chord]
  have h := mul_le_sin ht bd
  have aux : 2*t ≤ sin t*π := by
    rw [div_mul_eq_mul_div] at h
    exact (div_le_iff₀ pi_pos).mp h
  linarith [mul_le_mul_of_nonneg_left aux hr]

theorem full (a : p.pt i = d.L) (b : q.pt j = d.R) :
    q.lab j-p.lab i ≤ π/2*(q.pt j 0-p.pt i 0) := by
  obtain ⟨k,hk⟩ := d.short_arc
  have A := p.pay k i
  have B := q.pay j k
  rw [a,dist_comm] at A
  rw [b] at B
  rw [a,b]
  linarith [d.lead k,d.trail k,d.forward k]

include d in
theorem short_run (m : Mark p i) (n : Mark q j) :
    q.lab j-p.lab i ≤ π/2*(q.pt j 0-p.pt i 0) := by
  by_cases w : d.L 0 = d.R 0
  · have eq : d.L = d.R := by
      apply PiLp.ext;intro k;fin_cases k
      · exact w
      · exact d.l0.trans d.r0.symm
    exact d.full ((d.left_or_right m).elim id (fun a => a.trans eq.symm))
      ((d.right_or_left n).elim id (fun b => b.trans eq))
  rcases d.last j n.1 with z|out
  · have b0 : d.b j=0 := by linarith [d.ha j,d.hb j]
    have pj := d.start_point j (by linarith [d.ha j,d.hb j])
    have pi : p.pt i=d.L := by
      rcases d.left_or_right m with h|h
      · exact h
      have le := m.2 j (by rw [pj];exact d.l0)
      rw [h,pj] at le
      exact (w (le_antisymm d.lr le)).elim
    have pair := p.pay j i
    rw [pj,pi,dist_self] at pair
    rw [← d.still j b0,pj,pi,sub_self,mul_zero]
    linarith [d.forward j]
  rcases d.first i m.1 with a|z
  · exact d.full (d.start_point i a) (d.finish_point j out)
  · have b0 : d.b i=0 := by linarith [d.hb i,d.hc i]
    have qi := d.finish_point i (by linarith [d.hb i,d.hc i])
    have qj := d.finish_point j out
    have pair := q.pay j i
    rw [qj,qi,dist_self] at pair
    rw [d.still i b0,qi,qj,sub_self,mul_zero]
    linarith [d.forward i]
end Cell
#print axioms Cell.short_run
end
end DT.Ladder
