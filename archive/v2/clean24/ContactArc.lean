import PathBase
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section

lemma arch {x y z c : ℝ} (l : -(π/2) ≤ x) (r : z ≤ π+π/2)
    (a : x ≤ y) (b : y ≤ z) (hx : c < sin x) (hz : c < sin z) : c < sin y := by
  by_cases h : y ≤ π/2
  · exact hx.trans_le (Real.strictMonoOn_sin.monotoneOn ⟨l,a.trans h⟩ ⟨l.trans a,h⟩ a)
  · rw [← sin_pi_sub z] at hz
    rw [← sin_pi_sub y]
    exact hz.trans_le (Real.strictMonoOn_sin.monotoneOn ⟨by linarith,by linarith⟩
      ⟨by linarith,by linarith⟩ (by linarith))

lemma squeeze_z {a g y : ℝ} (h : Admissible a g y) :
    sin (g-a) < Z_inv a g y ∧ Z_inv a g y < sin (g+a) := by
  obtain ⟨u,v,l,r,b⟩ := h
  have p := mul_pos (sin_pos_of_pos_of_lt_pi u v) (cos_pos_of_mem_Ioo ⟨l,r⟩)
  obtain ⟨x,z⟩ := abs_lt.mp b
  rw [sin_sub,sin_add]
  unfold Z_inv
  constructor <;> linarith [mul_lt_mul_of_pos_left x p,mul_lt_mul_of_pos_left z p]

lemma from_squeeze {a g Z : ℝ} (ha : 0<a) (hb : a<π)
    (upper : g < π/2) (lower : -(π+π/2) < g)
    (l : sin (g-a) < Z) (r : Z < sin (g+a)) :
    Admissible a g ((Z-cos a*sin g)/(sin a*cos g)) ∧
      Z_inv a g ((Z-cos a*sin g)/(sin a*cos g)) = Z := by
  rw [sin_sub] at l
  rw [sin_add] at r
  have p : 0 < sin a*cos g := by linarith
  have cg := pos_of_mul_pos_right p (sin_pos_of_pos_of_lt_pi ha hb).le
  have gl : -(π/2) < g := by
    by_contra! f
    have neg := cos_nonneg_of_mem_Icc (x:=g+π) ⟨by linarith,by linarith⟩
    rw [cos_add_pi] at neg
    linarith
  refine ⟨⟨ha,hb,gl,upper,abs_lt.mpr ⟨(lt_div_iff₀ p).mpr (by linarith),
    (div_lt_iff₀ p).mpr (by linarith)⟩⟩,?_⟩
  unfold Z_inv
  rw [mul_div_cancel₀ _ p.ne'];ring

lemma steps {a b : ℝ} (ab : a ≤ b) : a+sin a ≤ b+sin b ∧ a-sin a ≤ b-sin b := by
  have u : |sin b - sin a| ≤ |b-a| := by
    rw [sin_sub_sin,abs_mul,abs_mul]
    have z := mul_le_mul (abs_cos_le_one ((b+a)/2)) (show |sin ((b-a)/2)| ≤ |(b-a)/2| from Real.abs_sin_le_abs)
      (abs_nonneg _) zero_le_one
    rw [abs_div] at z
    norm_num at z ⊢
    nlinarith
  rw [abs_of_nonneg (sub_nonneg.mpr ab)] at u
  obtain ⟨p,q⟩ := abs_le.mp u
  constructor <;> linarith

theorem to_contact {b a g k y w α : ℝ}
    (i : Admissible b g y) (o : Admissible a k w)
    (opp : Z_inv b g y + Z_inv a k w = 0)
    (ab : α < b) (aa : a ≤ α) (root : α + sin α = b - sin b)
    (ph : k + sin a = (-g - (b-α)) + sin α) :
    let θ := k+sin a
    let Z := Z_inv a k w
    ∀ t ∈ Icc a α, Admissible t (phase θ t) (ht θ Z t) ∧
       Z_inv t (phase θ t) (ht θ Z t) = Z := by
  intro θ Z t h
  obtain ⟨at',ta⟩ := h
  have qa := steps at'
  have qt := steps ta
  have l : sin (phase θ t-t) < Z := by
    have eq : -(phase θ t-t) = -(k+sin a) + (t+sin t) := by unfold phase θ;ring
    have u := arch (x:=a-k) (y:=-(phase θ t-t)) (z:=g+b) (c:=-Z)
      (by linarith [o.1,o.2.2.2.1]) (by linarith [i.2.1,i.2.2.2.1])
      (by linarith [qa.1]) (by linarith [qt.1])
      (by rw [show a-k = -(k-a) by ring,sin_neg];exact neg_lt_neg (squeeze_z o).1)
      (by unfold Z;linarith [(squeeze_z i).2])
    rw [sin_neg] at u
    exact neg_lt_neg_iff.mp u
  have r : Z < sin (phase θ t+t) := by
    apply arch (x:=k+a) (z:=b-g)
    · linarith [o.1,o.2.2.1]
    · linarith [i.2.1,i.2.2.1]
    · unfold phase θ;linarith [qa.2]
    · unfold phase θ;linarith [qt.2]
    · exact (squeeze_z o).2
    · rw [show b-g = -(g-b) by ring,sin_neg]
      unfold Z;linarith [(squeeze_z i).1]
  have tp := o.1.trans_le at'

  have u : phase θ t < π/2 := by
    unfold phase θ
    linarith [i.2.2.1,sin_pos_of_pos_of_lt_pi i.1 i.2.1,sin_pos_of_pos_of_lt_pi tp (ta.trans_lt (ab.trans i.2.1))]
  have v : -(π+π/2) < phase θ t := by
    unfold phase θ
    linarith [o.2.2.1,sin_pos_of_pos_of_lt_pi o.1 o.2.1,sin_le_one t,Real.two_le_pi]
  exact from_squeeze tp (ta.trans_lt (ab.trans i.2.1)) u v l r

end
end DT.Path19

