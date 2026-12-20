import Stamp25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open DT.Lean15G
set_option maxHeartbeats 2200000
set_option linter.constructorNameAsVariable false

def Sweep (W : Set P) (D : PBox) (first : Bool) (x o : Site) : Prop :=
  ∃ u > (0:ℝ), ∃ q b : P, D.mem q ∧ D.mem b ∧ ‖q‖ ≤ 1 ∧
    x.1 = o.1+u • q ∧ x.2-o.2 = (if first then u else -u) ∧
    Wind W x.1 b 0 ∧ Wind W x.1 (-b) 0

variable {x o : Site} {p : Plan} {a b l h : ℝ} {q : P} {D : PBox}
lemma len_control (m : Step o x) (e : x.1-o.1 = (x.2-o.2) • q) (u : 0 < x.2-o.2) :
    ‖q‖ ≤ 1 := by
  unfold Step at m
  rw [dist_comm,dist_eq_norm,e,norm_smul,Real.norm_eq_abs,abs_of_pos u] at m
  exact (mul_le_mul_iff_right₀ u).mp (by simpa using m)
lemma sweep_weld {W : Set P} {f : ℝ → Site} {v : ℝ → P}
    (r : ∀ t ∈ Icc a b, Speed f t (v t)) (k : Walk f (Icc a b))
    (w : ∀ t ∈ Icc a b, (f t).1 ∈ W)
    {t : ℝ} (m : t ∈ Ioo a b) (j : t ∈ Icc l h)
    (n : ∀ u ∈ Icc l h, D.mem (v u))
    (first : Bool) (o' : if first then l = a else h = b) :
    Sweep W (signP first D) first (f t) (f (if first then a else b)) := by
  have z := Ioo_subset_Icc_self m
  obtain ⟨c,hc,d,-⟩ := r t z
  have w₁ := Wind.scale0 hc (wind_back d z w m.1)
  have w₂ := Wind.scale0 (d:=-v t) hc (by rw [smul_neg];exact wind_forth d z w m.2)
  have m₀ := n t j
  cases first
  · change h = b at o'
    subst h
    have y : b ∈ Icc a b := ⟨z.1.trans z.2,le_rfl⟩
    obtain ⟨u,pu,q,hq,dx,dy⟩ := average
      (fun a0 s => r a0 (Icc_subset_Icc_left z.1 s)) m.2
      (fun _ s => n _ (Icc_subset_Icc_left j.1 s))
    have lq := len_control (q:=q) (k _ z _ y z.2) (by rw [dy];exact dx) (dy.symm ▸ pu)
    refine ⟨u,pu,-q,-v t,signP_ok false hq,signP_ok false m₀,by rwa [norm_neg],?_,?_,w₂,?_⟩
    · simp only [Bool.false_eq_true,ite_false,smul_neg,← dx];abel
    · simp only [Bool.false_eq_true,ite_false,← dy];ring
    · rw [neg_neg];exact w₁
  · change l = a at o'
    subst l
    have y : a ∈ Icc a b := ⟨le_rfl,z.1.trans z.2⟩
    obtain ⟨u,pu,q,hq,dx,dy⟩ := average
      (fun a0 s => r a0 (Icc_subset_Icc_right z.2 s)) m.1
      (fun _ s => n _ (Icc_subset_Icc_right j.2 s))
    have lq := len_control (q:=q) (k _ y _ z z.1) (by rw [dy];exact dx) (dy.symm ▸ pu)
    exact ⟨u,pu,q,v t,hq,m₀,lq,by simp only [ite_true,← dx];abel,dy,w₁,w₂⟩

lemma Road.sector_raw {r : Road} {i j : ℕ} (n : i ≤ j) (b : j ≤ cap)
    (z : tangentOK i j r = true) {t : ℝ}
    (w : t ∈ Icc (blend (lo p r) (hi p r) (tau i)) (blend (lo p r) (hi p r) (tau j))) :
    (sector i j r).mem (dir p r t) := by
  have e := active_pos p (r:=r)
  have g : 0 < hi p r - lo p r := sub_pos.mpr e
  obtain ⟨u,k,rfl⟩ := blend_hit (show t ∈ Icc (lo p r) (hi p r) from
    ⟨(blend_mem e.le (tau_unit (n.trans b))).1.trans w.1,
       w.2.trans (blend_mem e.le (tau_unit b)).2⟩)
  refine sector_mem p n b ?_ z
  exact ⟨(mul_le_mul_iff_right₀ g).mp (le_of_add_le_add_left w.1),
    (mul_le_mul_iff_right₀ g).mp (le_of_add_le_add_left w.2)⟩

def roadTest (first : Bool) (a : Skip) (l h : ℕ) (r : Road) :=
  edgePerm true a l h && edgePerm false a l h && Road.tangentOK l h r &&
    if first then decide (l=0) else decide (h=cap)
def roadDir (first : Bool) (c : Cell) (r : Road) :=
  signP first (flipP c.s.shift (Road.sector c.l c.h r))

lemma sweep_real {r : Road} {c : Cell} {u : Bool} {a : Skip}
    (k : c.s.allowed u = true) (e : c.s.key = .path r) (v : c.ok = true)
    (m : x ∈ c.port p a) (first : Bool) (w : roadTest first a c.l c.h r = true) :
    Sweep (available p u) (roadDir first c r) first x (c.s.pole p first) := by
  obtain ⟨h,i⟩ := m
  rw [Cell.set,e] at h
  obtain ⟨_,⟨t,ht,rfl⟩,rfl⟩ := h
  simp only [Cell.ok,e,PartID.limits,PartID.edge,Bool.and_eq_true,decide_eq_true_eq] at v
  simp only [roadTest,Bool.and_eq_true] at w
  have f := edge_ok e i ht true w.1.1.1 v.1.2
  have g := edge_ok e i ht false w.1.1.2 v.1.2
  have hb : Monotone (blend (Road.lo p r) (Road.hi p r)) := fun _ _ w => blend_mono (Road.le p r) w
  rw [Source.pole,e,baseSite]
  exact sweep_weld (f:=fun u => p.rep c.s.shift (Road.atRaw p r u))
    (fun _ ha => (Road.speed p (Road.tangent_has w.1.2) ha).rep p c.s.shift)
    (fun l m h n t => step_rep p _ (Road.walks p r l m h n t))
    (fun z hz => source_in (s:=c.s) (p:=p) (z:=Road.atRaw p r z) k (by rw [e];exact ⟨z,hz,rfl⟩))
    ⟨f,g⟩ ⟨hb ht.1,hb ht.2⟩
    (fun _ ma => flipP_ok _ (Road.sector_raw (p:=p) v.1.1 v.1.2 w.1.2 ma))
    first (by
      have jj := w.2
      cases first <;> simp only [Bool.false_eq_true,ite_false,ite_true,decide_eq_true_eq] at jj ⊢ <;>
        simp [jj,tau0,tau1,blend])
#print axioms sweep_real

end DT.Tiles25

