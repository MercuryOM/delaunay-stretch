import Route22
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Path22
noncomputable section
variable {U X z w a b t P Q : ℝ} {x : ℝ → ℝ}

open DT.Int22

variable {d : Bool} {i : ℕ} {s : SegCert} {c : Tile}
theorem propagate (b : Branch U X x) (v : sound d s c = true)
    (p : ∀ r ∈ arc d a w, inside s r) (e : enc s x a) (m : z ∈ arc d a w) :
    enc s x z := by
  have h : ∀ r ∈ arc d a w, HasDerivAt x (odeR U r (x r)) r :=
    fun r i => b.tr.ode r (includesZ v (p r i)).1
  have g := v
  simp only [sound,Bool.and_eq_true] at g
  obtain ⟨⟨y,f⟩,j⟩ := g.1.1.1.1.1.1
  cases d
  · have t {r : ℝ} (q : r ∈ Icc (-a) (-w)) : -r ∈ arc false a w :=
      ⟨by linarith [q.2],by linarith [q.1]⟩
    let F := fun r v => -odeR U (-r) v
    have deriv (r : ℝ) (l : r ∈ Icc (-a) (-w)) := DT.Central22.rev_d (h _ (t l))
    change z ∈ Icc w a at m
    have k : -z ∈ Icc (-a) (-w) := ⟨by linarith [m.2],by linarith [m.1]⟩
    have l := ode_lower_strict_Icc (f:=F) (x:=fun t => x (-t))
      (p:=fun t => ride s s.pLo (-t)) (p':=fun t => -rd s s.pLo (-t)) (by simpa using e.1)
      deriv (fun t _ => DT.Central22.rev_d (ride_d s s.pLo (-t)))
      (fun r q => by simpa [F] using (steer_ok b.a.u y f (p _ (t q))).2) _ k
    have r := ode_upper_strict_Icc (f:=F) (x:=fun t => x (-t))
      (q:=fun t => ride s s.pHi (-t)) (q':=fun t => -rd s s.pHi (-t)) (by simpa using e.2)
      deriv (fun t _ => DT.Central22.rev_d (ride_d s s.pHi (-t)))
      (fun r q => by simpa [F] using (steer_ok b.a.u y j (p _ (t q))).2) _ k
    simpa [enc] using And.intro l r
  · exact ⟨ode_lower_strict_Icc (f:=odeR U) e.1 h (fun t _ => ride_d s s.pLo t)
        (fun r q => (steer_ok b.a.u y f (p r q)).2) z m,
      ode_upper_strict_Icc (f:=odeR U) e.2 h (fun t _ => ride_d s s.pHi t)
        (fun r q => (steer_ok b.a.u y j (p r q)).2) z m⟩

lemma step_witness (b : Branch U X x) (v : run d i = true)
    (e : (input d i).mem (x (init d X i))) :
    (input d (i+1)).mem (x (init d X (i+1))) ∧ ∀ z ∈ view d X i, Witness U x z := by
  have y := v
  simp only [run,Bool.and_eq_true,decide_eq_true_eq] at y
  have ok := y.2
  have start := iv_step b v e
  have strict := y.1.1.1.1
  have body (z : ℝ) (m : z ∈ view d X i) := propagate b ok
    (a:=init d X i) (w:=dest d i) (fun _ h => zone b v h) start m
  refine ⟨output_iv v (body _ (dest_mem b d i)),fun z m => ⟨_,?_,close b ok (zone b v m) (body z m)⟩⟩
  rw [tile,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem strict,Option.getD_some]
  exact List.getElem_mem _

lemma split_arc {q : ℝ} (m : q ∈ arc d (-X) (dest d (i+1))) :
    q ∈ arc d (-X) (dest d i) ∨ q ∈ view d X (i+1) := by
  cases d <;> simp only [arc,view,init,Bool.false_eq_true,ite_false,ite_true,mem_Icc] at m ⊢
  · rcases le_total q (dest false i) with k|k
    · exact .inr ⟨m.1,k⟩
    · exact .inl ⟨k,m.2⟩
  · rcases le_total q (dest true i) with k|k
    · exact .inl ⟨m.1,k⟩
    · exact .inr ⟨k,m.2⟩

theorem follow (b : Branch U X x) (v : ∀ j ≤ i, run d j = true) :
    (input d (i+1)).mem (x (init d X (i+1))) ∧ ∀ z ∈ arc d (-X) (dest d i), Witness U x z := by
  induction i with
  | zero =>
    have h := central_x0_tight b.a.u b.a.hx b.a.eq b.a.ix b.a.init
    exact step_witness b (v 0 le_rfl) h
  | succ n ih =>
    obtain ⟨u,j⟩ := ih (fun k l => v k (by omega))
    obtain ⟨l,h⟩ := step_witness b (v _ le_rfl) u
    refine ⟨l,fun z m => ?_⟩
    exact (split_arc m).elim (j z) (h z)

#print axioms follow
end
end DT.Path22
