import Ordinate
namespace DT.Ladder
noncomputable section
variable {p q : Sites} {xs : List Step}

def Rising (p q : Sites) := SplitGate p → SplitGate q → atX p < atX q

inductive Increasing : List Step → Sites → Sites → Prop
| nil {p : Sites} : SplitGate p → Increasing [] p p
| single {p q : Sites} (d : DiskData p q) : Rising p q → Increasing [d.cost] p q
| cons {p q r : Sites} {ss : List Step} (d : DiskData p q) :
    Rising p q → SplitGate q → Increasing ss q r → Increasing (d.cost::ss) p r

theorem disk_rise (d : DiskData p q) :
    Rising p q ∨ (SplitGate p ∧ p=q ∧ ∀ i, d.cost.rail i=0) := by
  by_cases rise : Rising p q
  · exact .inl rise
  unfold Rising at rise
  push Not at rise
  obtain ⟨a,b,le⟩ := rise
  obtain ⟨rev,t⟩ := d.ordered_axis a b
  have eq := t (le_antisymm rev le)
  refine .inr ⟨a,?_,?_⟩
  · funext i;rw [d.start,d.stop,eq]
  · intro i;simp [DiskData.cost,eq]

theorem mono_finish (xs : List Step) {a b : Pair} (le : ∀ i, a i ≤ b i) :
    ∀ i, finish xs a i ≤ finish xs b i := by
  induction xs generalizing a b with
  | nil => exact le
  | cons d ss ih =>
    apply ih
    intro i
    apply min_le_min
    · linarith [le i]
    · linarith [le (!i)]

theorem zero_adv {s : Step} (zero : ∀ i, s.rail i = 0) (a : Pair) :
    ∀ i, advance s a i ≤ a i := by
  intro i
  apply (min_le_left _ _).trans
  rw [zero,add_zero]

theorem normalize_order (t : Through xs p q) :
    ∃ ys, Increasing ys p q ∧ ys.length ≤ xs.length ∧
      (∀ a i, finish xs a i ≤ finish ys a i) ∧ (ys=xs ∨ ys.length < xs.length) := by
  induction t with
  | single d =>
    rcases disk_rise d with rise|⟨op,eq,h⟩
    · exact ⟨_,.single d rise,le_rfl,fun _ _ => le_rfl,.inl rfl⟩
    · refine ⟨[],?_,by simp,fun a => zero_adv h a,.inr (by simp)⟩
      rw [← eq];exact .nil op
  | @cons p q r ss d gate _ ih =>
    obtain ⟨ys,new,le,better,eq⟩ := ih
    rcases disk_rise d with rise|⟨op,same,h⟩
    · refine ⟨_,.cons d rise gate new,by simpa using le,fun a => better (advance d.cost a),?_⟩
      rcases eq with rfl|short
      · exact .inl rfl
      · right;simpa using short
    · refine ⟨ys,?_,by simp;omega,?_,.inr (by simp;omega)⟩
      · rw [same];exact new
      · intro a i
        exact (better (advance d.cost a) i).trans (mono_finish ys (zero_adv h a) i)

theorem rises {u v U : ℝ} (t : Through xs (pole u) (pole v))
    (bad : U*(v-u) < price xs) :
    ∃ ys, Increasing ys (pole u) (pole v) ∧ 0 < ys.length ∧ ys.length ≤ xs.length ∧
      U*(v-u) < price ys := by
  obtain ⟨ys,chain,le,H,_⟩ := normalize_order t
  have non {a b : Sites} {zs : List Step} (g : Increasing zs a b) (no : ¬ SplitGate a) :
      0 < zs.length := by
    cases g with
    | nil hp => exact (no hp).elim
    | single => simp
    | cons => simp
  have length := non chain (fun hp => lt_irrefl (0:ℝ) hp.1)
  exact ⟨ys,chain,length,le,bad.trans_le (min_le_min (H _ true) (H _ false))⟩

theorem reduce_order {u v U : ℝ} (hu : Real.pi/2 ≤ U)
    (geo : Geometry xs (pole u) (pole v)) (bad : U*(v-u) < price xs) :
    ∃ (ys : List Step) (a b : ℝ), Increasing ys (pole a) (pole b) ∧
      0 < ys.length ∧ ys.length ≤ xs.length ∧ U*(b-a) < price ys := by
  rcases axis_reduction hu geo bad with ok|⟨zs,a,b,lt,t,gt⟩
  · obtain ⟨ys,h⟩ := rises ok bad
    exact ⟨ys,u,v,h⟩
  · obtain ⟨ys,y,pos,le,more⟩ := rises t gt
    exact ⟨ys,a,b,y,pos,le.trans lt.le,more⟩
#print axioms normalize_order
#print axioms reduce_order
end
end DT.Ladder
