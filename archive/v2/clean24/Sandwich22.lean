import Flow22
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Central22
noncomputable section

variable {U X z : ℝ} {x : ℝ → ℝ}
set_option maxRecDepth 4096
lemma band_interior {s : ℝ} (m : s ∈ band) : s ∈ interior ZDom := by
  rw [ZDom,interior_Icc];exact ⟨by linarith [m.1,center_eq],by linarith [m.2,center_eq]⟩
lemma initial_mem (a : Central U X x) : -X ∈ band := by
  have h := dottie_X_tight a.hx a.eq
  norm_num [Iv.mem,XIv,XLoZ,XHiZ,SR,S] at h
  exact ⟨by linarith [h.1,h.2,center_eq],by linarith [h.1,h.2,center_eq]⟩

def arg0 := XIv.neg.sub (Iv.ofIntScaled middle)
lemma initial (a : Central U X x) (f : Bool) :
    approx false f (-X) ≤ x (-X) ∧ x (-X) ≤ approx true f (-X) := by
  have h : arg0.mem (-X-center) :=
    Iv.mem_sub (Iv.mem_neg (dottie_X_tight a.hx a.eq)) (Iv.mem_ofIntScaled middle)
  have l := mem_evalZIv (coeff false f) arg0 h
  have r := mem_evalZIv (coeff true f) arg0 h
  have q := central_x0_tight a.u a.hx a.eq a.ix a.init
  have d : (evalZIv (coeff false f) arg0).hi ≤ x0LoZ ∧
      x0HiZ ≤ (evalZIv (coeff true f) arg0).lo := by cases f <;> decide
  exact ⟨l.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast d.1 :
      ((evalZIv (coeff false f) arg0).hi:ℝ) ≤ (x0LoZ:ℝ)) SR_pos.le).trans q.1),
    q.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast d.2 :
      (x0HiZ:ℝ) ≤ ((evalZIv (coeff true f) arg0).lo:ℝ)) SR_pos.le).trans r.1)⟩

lemma rev_d {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d (-z)) :
    HasDerivAt (fun t => f (-t)) (-d) z := by
  simpa [Function.comp_def] using! h.comp z (hasDerivAt_id' z).neg

lemma on_right (b : Branch U X x) (m : z ∈ band) (j : -X ≤ z) :
    approx false true z ≤ x z ∧ x z ≤ approx true true z := by
  have s : Icc (-X) z ⊆ band := Icc_subset_Icc (initial_mem b.a).1 m.2
  have d := fun t (h : t ∈ Icc (-X) z) => b.tr.ode t (band_interior (s h))
  have q : z ∈ Icc (-X) z := ⟨j,le_rfl⟩
  obtain ⟨u,v⟩ := initial b.a true
  exact ⟨ode_lower_strict_Icc (f:=odeR U) u d (fun t _ => diff false true t)
      (fun t h => by simpa using steer b.a.u false true (s h)) z q,
    ode_upper_strict_Icc (f:=odeR U) v d (fun t _ => diff true true t)
      (fun t h => by simpa using steer b.a.u true true (s h)) z q⟩

lemma on_left (b : Branch U X x) (m : z ∈ band) (j : z ≤ -X) :
    approx false false z ≤ x z ∧ x z ≤ approx true false z := by
  have s (t : ℝ) (h : t ∈ Icc X (-z)) : -t ∈ band :=
    ⟨by linarith [m.1,h.2],by linarith [(initial_mem b.a).2,h.1]⟩
  let F := fun t y => -odeR U (-t) y
  have d (t : ℝ) (h : t ∈ Icc X (-z)) := rev_d (b.tr.ode (-t) (band_interior (s t h)))
  have q : -z ∈ Icc X (-z) := ⟨by linarith,le_rfl⟩
  obtain ⟨u,v⟩ := initial b.a false
  have l := ode_lower_strict_Icc (f:=F) (x:=fun t => x (-t))
    (p:=fun t => approx false false (-t)) (p':=fun t => -rate false false (-t)) u d
    (fun t _ => rev_d (diff false false (-t))) (fun t h => by simpa [F] using steer b.a.u false false (s t h)) _ q
  have r := ode_upper_strict_Icc (f:=F) (x:=fun t => x (-t))
    (q:=fun t => approx true false (-t)) (q':=fun t => -rate true false (-t)) v d
    (fun t _ => rev_d (diff true false (-t))) (fun t h => by simpa [F] using steer b.a.u true false (s t h)) _ q
  simpa using And.intro l r

lemma sandwich (b : Branch U X x) (m : z ∈ band) :
    ∃ f, approx false f z ≤ x z ∧ x z ≤ approx true f z := by
  rcases le_total z (-X) with j|j
  · exact ⟨false,on_left b m j⟩
  exact ⟨true,on_right b m j⟩
#print axioms sandwich
end
end DT.Central22
