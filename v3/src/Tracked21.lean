import Seams21
open Real Set DT DT.Anchored19 DT.Layer20 DT.Path19 DT.Lean13E
open scoped Classical
namespace DT.Radial21
noncomputable section

variable {p : Plan} {i : ℕ} {t : ℝ}

lemma window_bounds (p : Plan) : Window 0 (-p.X) := by
  have a := dottie_X_tight p.ideal.sel.a.hx p.ideal.sel.a.eq
  norm_num [Iv.mem,XIv,XLoZ,XHiZ,SR,S] at a
  rw [Window,ctr_eq (by decide),w_eq,abs_le]
  norm_num
  constructor <;> linarith [a.1,a.2]

theorem tracked (hi : i < 16) (m : t ∈ times p.X) (k : Window i t) : Exit p i t := by
  induction i generalizing t with
  | zero => exact through hi (entry p) (window_bounds p) (begin_track p) m k m.1
  | succ i ih =>
    have v : i < 16 := by omega
    have u : i < 15 := by omega
    let z := ctr i + W
    have e : z-ctr i=W := by unfold z;ring
    have f : z-ctr (i+1) = -W := by
      unfold z;rw [ctr_eq v,ctr_eq hi,w_eq];push_cast;ring
    have d : z ≤ t := by linarith [f,(abs_le.mp k).1]
    have pos : 0 ≤ W := by rw [w_eq];norm_num
    have mz : z ∈ times p.X := by
      refine ⟨?_,d.trans m.2⟩
      have q := (abs_le.mp (window_bounds p)).2
      rw [ctr_eq (by decide)] at q
      unfold z;rw [ctr_eq v]
      norm_num at q
      linarith [(Nat.cast_nonneg (α:=ℝ) i)]
    have a := ih v mz (by rw [Window,e,abs_of_nonneg pos])
    exact through hi mz (by rw [Window,f,abs_neg,abs_of_nonneg pos]) (transfer u e f a) m k d

lemma coverage (m : t ∈ times p.X) : ∃ i, i < 16 ∧ Window i t := by
  have go (n : ℕ) (hn : n < 16) (w : t ≤ ctr n+W) : ∃ i, i < 16 ∧ Window i t := by
    induction n with
    | zero =>
      refine ⟨0,hn,abs_le.mpr ⟨?_,by linarith⟩⟩
      linarith [m.1,(abs_le.mp (window_bounds p)).1]
    | succ n ih =>
      have h : n < 16 := by omega
      by_cases e : t ≤ ctr n+W
      · exact ih h e
      refine ⟨n+1,hn,abs_le.mpr ⟨?_,by linarith⟩⟩
      rw [ctr_eq h,w_eq] at e
      rw [ctr_eq hn,w_eq];push_cast;linarith
  apply go 15 (by decide)
  rw [ctr_eq (by decide),w_eq]; norm_num;linarith [m.2]

theorem approximation (hi : i < 16) (m : t ∈ times p.X) (k : Window i t) :
    State p t (card i) (t-ctr i) 0.00000000002 0.00000000065 := by
  obtain ⟨r,l,a,b⟩ := tracked hi m k
  have n : (i:ℝ) < 16 := by exact_mod_cast hi
  have h : em i+0.000000000038 ≤ 0.00000000065 := by
    have j : (i:ℝ) ≤ 15 := by exact_mod_cast (show i ≤ 15 by omega)
    unfold em;linarith
  exact ⟨r.trans (by unfold er;linarith),l.trans h,a.trans h,b.trans h⟩
#print axioms tracked
#print axioms approximation
#print axioms coverage
end
end DT.Radial21
