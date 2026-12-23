import OppCore
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

open DT.Lean18B DT.Lean18Q DT.Lean18R

theorem expose_tail {x D : ℝ} {p : Sites} {pre post : List Step} {s t : Step}
    (hp : SplitGate p) (h : StrictTail x p (pre++s::t::post) D) (zero : t.rail false = 0) :
    ∃ u v w, ∃ a : DiskData u v, ∃ b : DiskData v w,
      s = a.cost ∧ t = b.cost ∧ Lead x p pre u a.x ∧ SplitGate u ∧ SplitGate v ∧ SplitGate w ∧
      a.x < b.x ∧ atX u < atX v ∧ atX v < atX w ∧ StrictTail b.x w post D := by
  induction pre generalizing x p with
  | nil =>
    rcases strictTail_cons_inv h with l|⟨v,a,rfl,xl,sv,ax,tail⟩
    · simp at l
    rcases strictTail_cons_inv tail with ⟨_,q,b,rfl,_⟩|⟨w,b,rfl,lt,sw,bx,y⟩
    · exact (last_disk_cannot_lower_contact b.resetRight sv zero).elim
    exact ⟨p,v,w,a,b,rfl,rfl,.nil xl,hp,sv,sw,lt,ax,bx,y⟩
  | cons z zs ih =>
    rcases strictTail_cons_inv h with l|⟨q,d,rfl,xl,sq,ax,tail⟩
    · simp at l
    obtain ⟨u,v,w,a,b,ea,eb,r,rest⟩ := ih sq tail
    exact ⟨u,v,w,a,b,ea,eb,.cons d xl sq ax r,rest⟩

theorem expose_first {D : ℝ} {s : Step} {ys : List Step} (h : StrictRun 0 (s::ys) D) :
    ∃ q, ∃ d : DiskData (pole 0) q, s = d.cost ∧ SplitGate q ∧ d.leftX = 0 ∧ StrictTail d.x q ys D := by
  suffices aux : ∀ {x : ℝ}, StrictRun x (s::ys) D →
      ∃ q, ∃ d : DiskData (pole x) q, s = d.cost ∧ SplitGate q ∧ d.leftX = x ∧ StrictTail d.x q ys D from aux h
  clear h
  intro x r
  cases r with
  | first d g _ tail => exact ⟨_,d.resetLeft,rfl,g,rfl,tail⟩

theorem extract_opp {D : ℝ} {xs ys : List Step} {s t : Step}
    (run : StrictRun 0 (xs++s::t::ys) D)
    (lo : Loose xs s) (sg : s.gate = 2)
    (a : s.rail true = 0) (b : 0 < s.rail false)
    (c : 0 < t.rail true) (d : t.rail false = 0) :
    ∃ S : OppData D (xs++s::t::ys), Loose (S.d₀.cost::S.midPre) S.d₁.cost := by
  cases xs with
  | nil =>
    obtain ⟨q,f,rfl,hq,_⟩ := expose_first run
    exact (first_disk_cannot_upper_contact f hq a).elim
  | cons k pre =>
    obtain ⟨q,f,rfl,hq,hL,tail⟩ := expose_first run
    obtain ⟨u,v,w,e,g,rfl,rfl,r,hu,hv,hw,lt,ea,eb,z⟩ := expose_tail hq tail d
    exact ⟨⟨q,f,hq,hL,pre,u,v,w,ys,hu,hv,hw,e,g,r,lt,ea,eb,z,a,b,c,d,sg,by simp⟩,lo⟩

theorem opp_labels {ρ D : ℝ} {zs : List Step} (S : OppData D zs)
    (hρ : π / 2 < ρ) (hD : 0 < D) (run : StrictRun 0 zs D) (bal : price zs = total zs)
    (lo : Loose (S.d₀.cost::S.midPre) S.d₁.cost)
    (eq : price zs = ρ * D)
    (mx : ∀ {D' : ℝ} {ys : List Step}, 0 < D' → StrictRun 0 ys D' → ys.length = zs.length → price ys ≤ ρ * D') : False := by
  let u := S.d₀.cost::S.midPre
  let a := S.d₁.cost
  let b := S.d₂.cost
  let p := finish u (flat 0)
  have r : zs = u ++ a::b::S.post := S.hxs_eq.trans (by simp [u,a,b])
  have run' : StrictRun 0 (u ++ a::b::S.post) D := r ▸ run
  have bal' : price (u ++ a::b::S.post) = total (u ++ a::b::S.post) := by rw [← r];exact bal
  have f := balanced_tight_at run' bal'
  have z : zs = (u++[a]) ++ b::S.post := by simpa using r
  have g := balanced_tight_at (z ▸ run : StrictRun 0 ((u++[a]) ++ b::S.post) D)
    (by rw [← z];exact bal)
  simp only [paste,finish] at g
  have A : advance a p true = p true := by rw [show advance a p true = p true + a.rail true from f true,S.h1_t,add_zero]
  have B : advance a p false = p false + a.rail false := f false
  have C : advance b (advance a p) true = p true + b.rail true := by
    exact (g true).trans (by rw [show advance a p true = p true from A])
  have E : advance b (advance a p) false = p false + a.rail false := by
    change advance b (advance a p) false = _
    have t : advance b (advance a p) false = advance a p false + b.rail false := g false
    rw [t,B,S.h2_f,add_zero]
  apply oppCore S hρ hD _ _ _ eq mx
  · change |(p true-p false)/2 - a.rail false/2| < 1
    change |advance a p true - advance a p false| < toll S.g_mid at lo
    rw [A,B,S.hg_mid] at lo
    exact abs_lt.mpr (by obtain ⟨l,h⟩ := abs_lt.mp lo; constructor <;> linarith)
  · exact (Lean18P.abs_halfDiff_le_iff_gate _ _).mpr
      (S.pre.gate _ (tight (flat 0) S.d₀.cost dist_nonneg).1)
  · have ub := (Lean18P.abs_halfDiff_le_iff_gate _ _).mpr (tight (advance a p) b dist_nonneg).1
    unfold Lean18P.halfDiff at ub
    rw [C,E] at ub
    change |(p true-p false)/2 - a.rail false/2 + b.rail true/2| ≤ b.gate/2
    convert ub using 2
    congr 1
    ring
#print axioms opp_labels

end
end DT.Turn

