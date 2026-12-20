import ContactArc
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section

open DT.Ladder DT.Ladder.Lean15A DT.Lean15D DT.Lean16D

lemma recover {θ Z t g y : ℝ} (hp : θ = g + sin t) (hz : Z_inv t g y = Z)
    (hc : sin t = 0 ∨ 0 < cos g) (U : ℝ) (K : ℝ → ℝ → ℝ → ℝ) :
    pathF U K θ Z t = F_K U K t g y := by
  have h : phase θ t = g := by unfold phase;linarith
  by_cases z : sin t = 0
  · simp only [pathF,h,F_K,z,zero_mul]
  have p : sin t*cos g ≠ 0 := mul_ne_zero z (hc.resolve_left z).ne'
  have v : ht θ Z t = y := by
    unfold ht
    rw [h,div_eq_iff p]
    unfold Z_inv at hz
    linarith
  rw [pathF,v,h]

lemma extend_contact {U : ℝ} {K : ℝ → ℝ → ℝ → ℝ} (s : Same U K) (c : Contact U K)
    {b a g k y w α : ℝ}
    (i : Admissible b g y) (o : Admissible a k w)
    (opp : Z_inv b g y + Z_inv a k w = 0)
    (ab : α < b) (aa : a ≤ α) (root : α + sin α = b - sin b)
    (ph : k + sin a = (-g - (b-α)) + sin α) :
    F_K U K a k w ≤ F_K U K b g y := by
  let θ := k+sin a
  let Z := Z_inv a k w
  have all := to_contact i o opp ab aa root ph
  have e : phase θ α = -g-(b-α) := by unfold phase θ;linarith
  obtain ⟨ha,he⟩ := all α ⟨aa,le_rfl⟩
  have comp := c b α g (phase θ α) y (ht θ Z α)
    ⟨i,ha,ab,root,e,by rw [show Z_inv α (phase θ α) (ht θ Z α)=Z from he];exact opp⟩
  have cmp : pathF U K θ Z a ≤ pathF U K θ Z α := by
    rcases aa.eq_or_lt with rfl | lt
    · exact le_rfl
    refine s _ _ _ _ ⟨o.1.le,lt,(ab.trans i.2.1).le,?_⟩
    intro t ht'
    exact (all t (Ioo_subset_Icc_self ht')).1.2.2
  rw [recover (g:=k) (y:=w) rfl rfl (.inr (cos_pos_of_mem_Ioo ⟨o.2.2.1,o.2.2.2.1⟩))] at cmp
  exact cmp.trans comp

lemma geomEnds {xs : List Step} {bs : List BoundDisk} (hs : StrictRunSync 0 xs 1 bs)
    (j : ℕ) (hj : j < bs.length) (i l : Bool) :
    let d := bs[j].d
    0 ≤ halfOut d ∧ halfOut d < halfIn d ∧ halfIn d ≤ π ∧
      (sin (halfOut d) = 0 ∨ 0 < cos (gOut l d)) ∧
      (sin (halfIn d) = 0 ∨ 0 < cos (gIn i d)) := by
  have n := hs.two_le
  have split := hs.geom_props.2.2.2.2.2.2.2.2.1
  have last : j+1 = bs.length → halfOut bs[j].d = 0 := by
    intro u
    have v : j = bs.length-1 := by omega
    obtain ⟨_,_,d,sp,_,eq⟩ := strictRunSync_last_is_resetRight hs
    subst j
    rw [eq]
    exact (virtual_right_angles d sp l).2.2.2.1
  have first : j=0 → halfIn bs[j].d = π := by
    rintro rfl
    obtain ⟨_,_,d,sp,_,eq⟩ := strictRunSync_first_is_resetLeft hs
    rw [eq]
    exact (virtual_left_angles d sp i).2.2.2.1
  have inn : 0<j → 0<halfIn bs[j].d ∧ 0<cos (gIn i bs[j].d) := by
    intro k
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero k.ne'
    have a := split m hj
    obtain ⟨_,_,_,_,_,p,_,_,_,g,h,_⟩ := split_start_angle_bounds bs[m+1].d (a.1 ▸ a.2.1) i
    exact ⟨p,cos_pos_of_mem_Ioo ⟨g,h⟩⟩
  have out : j+1<bs.length → halfOut bs[j].d < π ∧ 0<cos (gOut l bs[j].d) := by
    intro k
    obtain ⟨_,_,_,_,_,_,p,_,_,g,h,_⟩ := split_stop_angle_bounds bs[j].d (split j k).2.1 l
    exact ⟨p,cos_pos_of_mem_Ioo ⟨g,h⟩⟩
  refine ⟨(halfOut_mem_Icc _).1,?_,(halfIn_mem_Icc _).2,?_,?_⟩
  · by_cases a : j=0
    · rw [first a];exact (out (by omega)).1
    by_cases b : j+1=bs.length
    · rw [last b];exact (inn (by omega)).1
    exact halfOut_lt_halfIn_of_ne _ (strictRunSync_interior_gates_ne hs j (by omega) (by omega))
  · by_cases b : j+1=bs.length
    · exact .inl (by rw [last b,sin_zero])
    exact .inr (out (by omega)).2
  · by_cases b : j=0
    · exact .inl (by rw [first b,sin_pi])
    exact .inr (inn (by omega)).2

theorem disk_tests {U : ℝ} {K : ℝ → ℝ → ℝ → ℝ} (s : Same U K) (c : Contact U K) : DiskTests U K := by
  intro xs bs hs σ _ _ _
  constructor
  · intro j hj _ d θ β eq dom zi zo
    obtain ⟨a,l,b,ho,hi⟩ := geomEnds hs j hj (σ j) (σ (j+1))
    have z : -sin β = signVal (σ j) * cos bs[j].a := by
      unfold β
      cases σ j <;> simp [signVal,sin_sub] <;> ring
    have arc : goodArc θ (-sin β) d.a d.b := by
      refine ⟨?_,?_,?_,fun t h => dom t h.1 h.2⟩ <;>
        simp only [d,buildSatDisks_getElem,buildSatDiskAt]
      · exact a
      · exact l
      · exact b
    have h := s _ _ _ _ arc
    rw [recover eq (zo.trans z.symm) (by simp only [d,buildSatDisks_getElem,buildSatDiskAt];exact ho),
        recover (θ:=θ) rfl (zi.trans z.symm) (by simp only [d,buildSatDisks_getElem,buildSatDiskAt];exact hi)] at h
    exact h
  · intro j p r ne d _ alpha zi zo
    obtain ⟨α,_,ab,aa,root,ph⟩ := alpha
    obtain ⟨_,a,l,b,gl,gr,kl,kr,iy,ow,_⟩ := buildSatDisks_interior_fields σ hs j p r
    have sg : signVal (σ j) + signVal (σ (j+1)) = 0 := by
      cases u : σ j <;> cases v : σ (j+1) <;> simp_all only [u,v,signVal] <;> norm_num at *
    apply extend_contact s c _ _ _ ab aa root ph
    · exact ⟨a.trans l,b,gl,gr,iy⟩
    · exact ⟨a,l.trans b,kl,kr,ow⟩
    · rw [zi,zo,← add_mul,sg,zero_mul]
#print axioms disk_tests

end
end DT.Path19

