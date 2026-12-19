import Power
import Conclusion
import Mathlib.Analysis.InnerProductSpace.Calculus
open Filter Topology Metric
open scoped RealInnerProductSpace
namespace DT
noncomputable section

def Sample (T : ℕ → Mesh) (K : Set P) :=
  ∀ z ∈ K, ∃ a : ℕ → P, (∀ n, a n ∈ (T n).sites) ∧ Tendsto a atTop (𝓝 z)

def val (s : ℝ) (v z : P) := s * ‖z‖^2 - 2 * ⟪v,z⟫

def Support (K : Set P) (p q : P) (s : ℝ) (v : P) :=
  0 ≤ s ∧ s + ‖v‖ = 1 ∧ val s v p = val s v q ∧ ∀ z ∈ K, val s v p ≤ val s v z

theorem score (c z : P) (s : ℝ) :
    val s (s • c) z = s * (dist c z ^ 2 - ‖c‖^2) := by
  simp only [val,real_inner_smul_left,dist_eq_norm,norm_sub_sq_real]
  ring

theorem finite_support {T : Mesh} {p q : P} (edge : T.edge p q) :
    ∃ s v, Support (↑T.sites) p q s v := by
  obtain ⟨c,e,h⟩ := T.empty edge
  let s := (1+‖c‖)⁻¹
  have pos : 0 < s := inv_pos.mpr (by linarith [norm_nonneg c])
  refine ⟨s,s • c,pos.le,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos]
    have id : s*(1+‖c‖)=1 := inv_mul_cancel₀ (by linarith [norm_nonneg c])
    linarith
  · rw [score,score,e]
  · intro z hz
    rw [score,score]
    exact mul_le_mul_of_nonneg_left
      (by linarith [pow_le_pow_left₀ dist_nonneg (h z hz) 2]) pos.le

theorem val_lim {s : ℕ → ℝ} {v z : ℕ → P} {a : ℝ} {b c : P}
    (hs : Tendsto s atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b))
    (hz : Tendsto z atTop (𝓝 c)) :
    Tendsto (fun i => val (s i) (v i) (z i)) atTop (𝓝 (val a b c)) :=
  (hs.mul (hz.norm.pow 2)).sub ((hv.inner hz).const_mul 2)

theorem limit_support {T : ℕ → Mesh} {K : Set P} (dense : Sample T K)
    {j : ℕ → ℕ} (hj : StrictMono j) {x y : ℕ → P} {p q : P}
    (edge : ∀ n, (T (j n)).edge (x n) (y n))
    (xp : Tendsto x atTop (𝓝 p)) (yq : Tendsto y atTop (𝓝 q)) :
    ∃ s v, Support K p q s v := by
  choose s v hv using fun i => finite_support (edge i)
  have box (i : ℕ) : (s i,v i) ∈ Set.Icc (0:ℝ) 1 ×ˢ closedBall (0:P) 1 := by
    obtain ⟨lo,norm,_,_⟩ := hv i
    exact ⟨⟨lo,by change s i ≤ 1; linarith [norm_nonneg (v i)]⟩,
      mem_closedBall.mpr (by change dist (v i) 0 ≤ 1; rw [dist_zero_right]; linarith)⟩
  obtain ⟨⟨a,b⟩,mem,k,hk,lim⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0:P) 1)).tendsto_subseq
      (x:=fun i => (s i,v i)) box
  have sa : Tendsto (s ∘ k) atTop (𝓝 a) := (continuous_fst.tendsto (a,b)).comp lim
  have vb : Tendsto (v ∘ k) atTop (𝓝 b) := (continuous_snd.tendsto (a,b)).comp lim
  have X := val_lim sa vb (xp.comp hk.tendsto_atTop)
  have Y := val_lim sa vb (yq.comp hk.tendsto_atTop)
  refine ⟨a,b,mem.1.1,?_,?_,?_⟩
  · exact tendsto_nhds_unique (sa.add vb.norm)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hv (k n)).2.1.symm))
  · exact tendsto_nhds_unique X
      (Y.congr' (Eventually.of_forall fun n => (hv (k n)).2.2.1.symm))
  · intro z hz
    obtain ⟨w,sites,conv⟩ := dense z hz
    have Z := val_lim sa vb (conv.comp (hj.tendsto_atTop.comp hk.tendsto_atTop))
    exact le_of_tendsto_of_tendsto X Z
      (Eventually.of_forall fun n => (hv (k n)).2.2.2 _ (sites _))
#print axioms limit_support
end
end DT
