import Speed21
import Track21
import Cards21
open Real Set DT DT.Anchored19 DT.Layer20 DT.Path19 DT.Lean13E
open scoped Classical
namespace DT.Radial21
noncomputable section

structure State (p : Plan) (z : ℝ) (c : Card) (u e d : ℝ) : Prop where
  r : |rho p z-evalZ c.ρ u| ≤ e
  l : |Ht p z-evalZ c.l u| ≤ d
  a : |Mx p z-evalZ c.a u| ≤ d
  b : |My p z-evalZ c.b u| ≤ d

def er (i : ℕ) : ℝ := 0.000000000016 + i*0.0000000000002
def em (i : ℕ) : ℝ := 0.000000000001 + i*0.00000000004

def ctr (i : ℕ) := mid (readSeg i)
def Window (i : ℕ) (z : ℝ) := |z-ctr i| ≤ W
def Entry (p : Plan) (i : ℕ) (z : ℝ) := State p z (card i) (z-ctr i) (er i) (em i)
def Exit (p : Plan) (i : ℕ) (z : ℝ) := State p z (card i) (z-ctr i) (er i) (em i+0.000000000038)

variable {i : ℕ} {p : Plan} {t a : ℝ}
lemma series (hi : i < 16) : segs[i]? = some (readSeg i) := by
  have h : i < segs.length := by rw [show segs.length = 16 by decide];exact hi
  simp [readSeg,List.getElem?_eq_getElem h]

lemma index_test (hi : i < 16) : checkSegBool (readSeg i) = true := by
  have k := all_segs_ok i hi
  unfold checkSegIdx at k
  rw [series hi] at k
  exact k

lemma ctr_eq (hi : i < 16) : ctr i = -0.724845 + i*0.02851 := by
  have k : (readSeg i).m = -72484500000000000000 + i*2851000000000000000 := by
    interval_cases i <;> decide
  unfold ctr mid
  rw [k]
  push_cast
  unfold SR S;push_cast;ring
lemma w_eq : W = 0.014255 := by norm_num [W,segWZ,SR,S]

lemma estimates (hi : i < 16) (m : t ∈ times p.X) (k : Window i t) :
    Residual (card i) (t-ctr i) (p.s.x t) t := by
  have a := p.ideal.sel.a
  have n := Ioo_subset_Icc_self (valid m)
  refine residual (index_test hi) (all i hi) (p.s.hx_lo t n) (p.s.hx_hi t n) k ?_
  apply ode_x_tight_enclosure a.u a.hx a.eq a.ix a.init rfl a.ode i _ (series hi) t
  have j := abs_le.mp k
  unfold ctr mid W at j
  rw [mem_Icc,max_le_iff,le_min_iff]
  push_cast
  exact ⟨⟨m.1,by rw [sub_div];linarith⟩,m.2,by rw [add_div];linarith⟩

lemma through (hi : i < 16) (ma : a ∈ times p.X) (wa : Window i a) (q : Entry p i a)
    (mt : t ∈ times p.X) (wt : Window i t) (h : a ≤ t) : Exit p i t := by
  have sub : Icc a t ⊆ times p.X := Icc_subset_Icc ma.1 mt.2
  have r := abs_le.mp wa
  have s := abs_le.mp wt
  have width : t-a ≤ 0.029 := by linarith [w_eq]
  have e : ∀ z ∈ Icc a t, Residual (card i) (z-ctr i) (p.s.x z) z :=
    fun z hz => estimates hi (sub hz) (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)
  have rk : ∀ z ∈ Icc a t, |rho p z - evalZ (card i).ρ (z-ctr i)| ≤ er i :=
    fun _ m => track_r sub (by unfold er; linarith [(Nat.cast_nonneg (α:=ℝ) i)]) q.r
      (fun z j => (e z j).eq) m
  have rr : er i ≤ 0.00000000002 := by
    have u : (i:ℝ) < 16 := by exact_mod_cast hi
    unfold er;linarith
  have d := fun z (m : z ∈ Icc a t) => rates (sub m) (e z m) ((rk z m).trans rr)
  have b : t ∈ Icc a t := ⟨h,le_rfl⟩
  exact ⟨rk t b,track_s width (fun _ m => ht_d (sub m)) q.l (fun z j => (d z j).1) b,
    track_s width (fun _ m => mx_d (sub m)) q.a (fun z j => (d z j).2.1) b,
    track_s width (fun _ m => my_d (sub m)) q.b (fun z j => (d z j).2.2) b⟩
#print axioms through
end
end DT.Radial21
