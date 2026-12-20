import Pass20
open Real Set Filter Topology DT DT.Lean13K DT.Lean16H DT.CoverageLedger
open scoped RealInnerProductSpace Classical
namespace DT.Layer20
noncomputable section

namespace Entry
def ultra := Ultrafilter.of (atTop : Filter ℕ)
abbrev seqF : Filter ℕ := ultra
lemma limit_exists {α : Type} [TopologicalSpace α] {D : Set α} (k : IsCompact D)
    (w : ℕ → α) (m : ∀ j, w j ∈ D) : ∃ a ∈ D, Tendsto w seqF (𝓝 a) := by
  obtain ⟨a,ha,lt⟩ := k.ultrafilter_le_nhds (ultra.map w)
    (by rw [Ultrafilter.coe_map]; apply le_principal_iff.mpr;rw [Filter.mem_map];exact Eventually.of_forall m)
  exact ⟨a,ha,lt⟩

structure Converges (e : ℕ → Entry) (a : Entry) : Prop where
  t : Tendsto (fun n => (e n).time) seqF (𝓝 a.time)
  x : Tendsto (fun n => (e n).x) seqF (𝓝 a.x)
  y : Tendsto (fun n => (e n).y) seqF (𝓝 a.y)

variable {E F : ℕ → Entry} {a b : Entry} {K : Set P} {h : P → ℝ} {T : ℕ → Mesh}
lemma before_lim (u : Converges E a) (v : Converges F b)
    (order : ∀ j, before (E j) (F j)) : before a b := by
  rcases (Ultrafilter.eventually_or (f:=ultra)).mp (Eventually.of_forall order) with e|e
  · left
    have t := tendsto_nhds_unique (u.t.congr' (e.mono (fun _ w => congrArg time w))) v.t
    have x := tendsto_nhds_unique (u.x.congr' (e.mono (fun _ w => congrArg Entry.x w))) v.x
    have y := tendsto_nhds_unique (u.y.congr' (e.mono (fun _ w => congrArg Entry.y w))) v.y
    cases a;cases b;congr
  · right
    exact le_of_tendsto_of_tendsto ((u.t.add (u.x.dist u.y)).add (u.y.dist v.x)) v.t e

lemma long_lim (d : Converges E a) (e : ∀ n, (T n).edge (E n).x (E n).y)
    (long : Long T h) : h a.y - h a.x ≤ a.len := by
  by_cases ne : a.x = a.y
  · simp [len,ne]
  have cp : MapClusterPt (a.x,a.y) atTop (fun n => ((E n).x,(E n).y)) :=
    (d.x.prodMk_nhds d.y).mapClusterPt.mono (Ultrafilter.of_le _)
  obtain ⟨j,hj,c⟩ := cp.tendsto_subseq
  exact long j hj (fun n => (E (j n)).x) (fun n => (E (j n)).y) a.x a.y (fun n => e (j n)) ((continuous_fst.tendsto (a.x,a.y)).comp c) ((continuous_snd.tendsto (a.x,a.y)).comp c) ne

lemma limit_segment {L t : ℝ} {p : P} {w : ℕ → ℝ}
    (compact : IsCompact K) (sub : ∀ n, ∀ x ∈ (T n).sites, x ∈ K)
    (cts : ContinuousOn h K) (long : Long T h)
    (bound : ∀ n, w n ≤ L) (m : ∀ n, Meets h (T n) p t (w n) (E n)) :
    ∃ a, Converges E a ∧ Valid K h t L a := by
  have e := fun n => (m n).adj
  have l := fun n => sub n _ ((T n).ends (e n)).1
  have r := fun n => sub n _ ((T n).ends (e n)).2.1
  obtain ⟨s,sm,st⟩ := limit_exists (isCompact_Icc (a:=0) (b:=L)) (fun n => (E n).time)
    (fun n => ⟨(m n).spans.start,(le_add_of_nonneg_right (show 0 ≤ (E n).len from dist_nonneg)).trans
      ((m n).spans.stop.trans (bound n))⟩)
  obtain ⟨x,xm,xt⟩ := limit_exists compact (fun n => (E n).x) l
  obtain ⟨y,ym,yt⟩ := limit_exists compact (fun n => (E n).y) r
  have c : Converges E ⟨s,x,y⟩ := ⟨st,xt,yt⟩
  have tx := (cts x xm).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨xt,Eventually.of_forall l⟩)
  have ty := (cts y ym).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨yt,Eventually.of_forall r⟩)
  refine ⟨_,c,⟨sm.1,?_,?_,?_⟩,xm,ym,long_lim c e long⟩
  · exact le_of_tendsto (st.add (xt.dist yt)) (Eventually.of_forall
      (fun n => (m n).spans.stop.trans (bound n)))
  · exact le_of_tendsto tx (Eventually.of_forall (fun n => (m n).spans.low))
  · exact ge_of_tendsto ty (Eventually.of_forall (fun n => (m n).spans.high))
#print axioms limit_segment
end Entry
end
end DT.Layer20
