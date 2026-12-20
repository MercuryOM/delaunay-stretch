import Mono24
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper DT.Int22
namespace DT.Fast24

variable {r : Radix} {t : ℝ × ℝ × ℝ} {p q : Code} {a b : ℝ}
def joinSame (p q : Code) : Code := ⟨p.d,p.den,p.mag+q.mag,p.num+q.num⟩
def liftDen (p : Code) (d : ℕ) : Code :=
  ⟨p.d,d,(d/p.den:ℕ)*p.mag,(d/p.den:ℕ)*p.num⟩
def power (p : Code) (n : ℕ) : Code :=
  ⟨(p.d.1*n,p.d.2.1*n,p.d.2.2*n),p.den^n,p.mag^n,p.num^n⟩
def point (r : Radix) (v : Tr) : Code := ⟨v,1,1,r.signif v⟩
def face (v : Tr) : Code := ⟨v,1,1,1⟩
def first : Tr := (1,0,0)
def second : Tr := (0,1,0)
def third : Tr := (0,0,1)
def unit (r : Radix) (v : Tr) : Code := joinSame (point r v) (face v)
def patch (r : Radix) (d : Tr) :=
  times (power (unit r first) d.1)
    (times (power (unit r second) d.2.1) (power (unit r third) d.2.2))
def ascend (r : Radix) (d : Tr) (p : Code) := times p (patch r (d-p.d))
def add (r : Radix) (p q : Code) : Code :=
  let d := p.d ⊔ q.d
  let h := Nat.lcm p.den q.den
  joinSame (liftDen (ascend r d p) h) (liftDen (ascend r d q) h)

lemma Represents.join (f : Represents r t p a) (g : Represents r t q b)
    (e₁ : p.d = q.d) (e₂ : p.den = q.den) :
    Represents r t (joinSame p q) (a+b) := by
  obtain ⟨h,α,w,e,c,hu,hm,hi,hf⟩ := f
  obtain ⟨_,β,v,j,d,ku,km,ki,kf⟩ := g
  refine ⟨h,α ⊕ β,inferInstance,Sum.elim e j,Sum.elim c d,?_,?_,?_,?_⟩
  · intro i
    cases i with
    | inl i => exact hu i
    | inr i => exact e₁.symm ▸ ku i
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,joinSame]
    exact add_le_add hm km
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,joinSame,hi,ki]
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,joinSame,hf]
    rw [e₁,kf,e₂,mul_add]

lemma Represents.liftDen (f : Represents r t p a) {d : ℕ} (m : p.den ∣ d) (v : 0 < d) :
    Represents r t (liftDen p d) a := by
  have g := f.scale ((d/p.den:ℕ):ℤ)
  obtain ⟨-,α,w,e,c,hu,hm,hi,hf⟩ := g
  refine ⟨v,α,w,e,c,hu,?_,hi,?_⟩
  · simpa only [DT.Fast24.liftDen,scaleZ,abs_of_nonneg (Int.natCast_nonneg _)] using hm
  · simp only [scaleZ,DT.Fast24.liftDen,Int.cast_natCast] at hf ⊢
    rw [hf]
    rw [← mul_assoc,mul_comm (p.den:ℝ),← Nat.cast_mul,Nat.div_mul_cancel m]

lemma Represents.power (f : Represents r t p a) (n : ℕ) :
    Represents r t (power p n) (a^n) := by
  induction n with
  | zero => simpa [DT.Fast24.power,scalar] using (rep_scalar (r:=r) (t:=t) 1)
  | succ n ih =>
    have eq : DT.Fast24.power p (n+1) = DT.Fast24.times (DT.Fast24.power p n) p := by
      simp [DT.Fast24.power,pow_succ,DT.Fast24.times,Nat.mul_succ,Prod.ext_iff]
      <;> rfl
    rw [eq,pow_succ]
    exact ih.times f

lemma rep_point (v : Tr) : Represents r t (point r v) (wt t v v) := by
  refine ⟨by simp [point],Unit,inferInstance,fun _ => v,fun _ => 1,?_⟩
  simp [point]
lemma rep_face (v : Tr) : Represents r t (face v) (wt t v (0,0,0)) := by
  refine ⟨by simp [face],Unit,inferInstance,fun _ => (0,0,0),fun _ => 1,?_⟩
  simp [face,Radix.signif,Radix.addr]
  exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
lemma rep_unit (v : Tr) (m : v = first ∨ v = second ∨ v = third) :
    Represents r t (unit r v) 1 := by
  have k := (rep_point (r:=r) (t:=t) v).join (rep_face v) rfl rfl
  have h : wt t v v + wt t v (0,0,0) = 1 := by
    rcases m with rfl|rfl|rfl <;> simp [wt,col,first,second,third]
  rw [h] at k
  exact k

lemma rep_patch (d : Tr) : Represents r t (patch r d) 1 := by
  have k := ((rep_unit (r:=r) (t:=t) first (.inl rfl)).power d.1).times
    (((rep_unit second (.inr (.inl rfl))).power d.2.1).times
      ((rep_unit third (.inr (.inr rfl))).power d.2.2))
  simpa only [one_pow,mul_one] using! k
lemma patch_dim (d : Tr) : (patch r d).d = d := by
  ext <;> simp [patch,times,power,unit,joinSame,point,first,second,third]
lemma patch_den (d : Tr) : (patch r d).den = 1 := by
  simp [patch,times,power,unit,joinSame,point]
lemma ascend_dim {d : Tr} (h : p.d ≤ d) : (ascend r d p).d = d := by
  simp only [ascend,times,patch_dim]
  exact Prod.ext (Nat.add_sub_of_le h.1) (Prod.ext (Nat.add_sub_of_le h.2.1) (Nat.add_sub_of_le h.2.2))
lemma ascend_den (d : Tr) : (ascend r d p).den = p.den := by
  simp [ascend,times,patch_den]
lemma Represents.ascend (f : Represents r t p a) (d : Tr) :
    Represents r t (ascend r d p) a := by
  simpa only [mul_one] using! f.times (rep_patch (d-p.d))
lemma Represents.add (f : Represents r t p a) (g : Represents r t q b) :
    Represents r t (add r p q) (a+b) := by
  have v := Nat.lcm_pos f.1 g.1
  have u := (f.ascend (p.d ⊔ q.d)).liftDen (by rw [ascend_den];exact Nat.dvd_lcm_left _ _) v
  have w := (g.ascend (p.d ⊔ q.d)).liftDen (by rw [ascend_den];exact Nat.dvd_lcm_right _ _) v
  exact u.join w (by simp only [DT.Fast24.liftDen,ascend_dim le_sup_left,ascend_dim le_sup_right]) rfl


end DT.Fast24

