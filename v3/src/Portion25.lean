import Series25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

set_option linter.constructorNameAsVariable false
inductive PartID
 | path (a : Road)
 | line (a : Beam)
 | extras
 deriving DecidableEq, Repr

def boundN (f : ℕ → Room) (l h : ℕ) := stow (casesB f l (h-l))
def extraU (n : ℕ) := extraB ⟨n%6,Nat.mod_lt _ (by decide)⟩

namespace PartID
def edge : PartID → ℕ
 | .path _ => cap
 | .line _ => 46
 | .extras => 5

def limits (k : PartID) (l h : ℕ) : Bool :=
  decide (l ≤ h) && decide (h ≤ k.edge) &&
  match k with
  | .path r => r.ready l && r.ready h
  | _ => true
def ceil (k : PartID) (n : ℕ) := match k with | .path _ => n | _ => n+1

variable (p : Plan)
noncomputable def portion (l h : ℕ) : PartID → Part
 | .path r => Road.atN p r '' Icc (tau l) (tau h)
 | .line b => {x | (x = Beam.origin p b ∧ l ≤ 46 ∧ 46 ≤ h) ∨
                ∃ n, l ≤ min n 46 ∧ min n 46 ≤ h ∧ x = Beam.pts p b n}
 | .extras => p.extra '' {i | l ≤ i.val ∧ i.val ≤ h}
noncomputable def all : PartID → Part
 | .path r => Road.whole p r
 | .line b => Beam.whole p b
 | .extras => range p.extra
def cover (k : PartID) (j l h : ℕ) : Span :=
  let f := repeatB j
  match k with
  | .path r => pack (f (r.get l)) (f (r.get h))
  | .line b => boundN (fun n => f (b.single n)) l h
  | .extras => boundN (fun n => f (extraU n)) l h
lemma whole (k : PartID) : portion p 0 k.edge k = all p k := by
  cases k with
  | path r => simp only [edge,portion,all,Road.whole_eq,tau0,tau1]
  | line b =>
    ext x
    simp only [edge,portion,all,Beam.whole,ray,Beam.pts,mem_insert_iff,mem_ofPred_eq,mem_range,
      Nat.zero_le,le_refl,min_le_right,true_and,and_true,eq_comm]
  | extras =>
    ext x
    simp only [edge,portion,all,mem_image,mem_range,mem_ofPred_eq,Nat.zero_le,true_and]
    exact ⟨fun ⟨i,_,r⟩ => ⟨i,r⟩,fun ⟨i,r⟩ => ⟨i,by omega,r⟩⟩

lemma bisect (k : PartID) (l h n : ℕ) : portion p l h k ⊆
    portion p l n k ∪ portion p (k.ceil n) h k := by
  intro x hx
  cases k with
  | path r =>
    obtain ⟨s,m,e⟩ := hx
    rcases le_total s (tau n) with v|v
    · exact Or.inl ⟨s,⟨m.1,v⟩,e⟩
    · exact Or.inr ⟨s,⟨v,m.2⟩,e⟩
  | line b =>
    simp only [portion,ceil,mem_union,mem_ofPred_eq] at hx ⊢
    rcases hx with ⟨r,u,v⟩|⟨j,u,v,r⟩
    · by_cases m : 46 ≤ n
      · exact Or.inl (.inl ⟨r,u,m⟩)
      · exact Or.inr (.inl ⟨r,by omega,v⟩)
    · by_cases m : min j 46 ≤ n
      · exact Or.inl (.inr ⟨j,u,m,r⟩)
      · exact Or.inr (.inr ⟨j,by omega,v,r⟩)
  | extras =>
    obtain ⟨i,l,r⟩ := hx
    rcases le_or_gt i.val n with a|a
    · exact Or.inl ⟨i,⟨l.1,a⟩,r⟩
    · exact Or.inr ⟨i,⟨a,l.2⟩,r⟩

lemma part_subset {l h : ℕ} {k : PartID} (m : h ≤ k.edge) : portion p l h k ⊆ all p k := by
  intro x hx
  cases k with
  | path r =>
    rw [all,Road.whole_eq]
    obtain ⟨s,u,rfl⟩ := hx
    exact ⟨s,⟨(tau_unit (Nat.zero_le cap)).1.trans
      ((tau_le (Nat.zero_le l)).trans u.1), u.2.trans (tau_unit m).2⟩,rfl⟩
  | line b =>
    rcases hx with ⟨r,-⟩|⟨j,-,-,r⟩
    · exact Or.inl r
    · exact Or.inr ⟨j,r.symm⟩
  | extras =>
    obtain ⟨j,-,r⟩ := hx
    exact ⟨j,r⟩
lemma part_point {l h : ℕ} {k : PartID} (f : l ≤ h) (g : h ≤ k.edge) :
    (portion p l h k).Nonempty := by
  cases k with
  | path r => exact ⟨_,tau l,⟨le_rfl,tau_le f⟩,rfl⟩
  | line b =>
    have z : l ≤ 46 := f.trans g
    exact ⟨Beam.pts p b l,Or.inr ⟨l,by omega,by omega,rfl⟩⟩
  | extras =>
    change h ≤ 5 at g
    exact ⟨_,⟨l,by omega⟩,⟨le_rfl,f⟩,rfl⟩

lemma encloses {j l h : ℕ} {k : PartID} (a : k.limits l h = true)
    {x : Site} (m : x ∈ portion p l h k) :
    (k.cover j l h).mem (offset p (p.rep j x)) := by
  simp only [limits,Bool.and_eq_true,decide_eq_true_eq] at a
  cases k with
  | path r =>
    obtain ⟨u,w,rfl⟩ := m
    have h₀ : h ≤ cap := a.1.2
    have l₀ := a.1.1.trans h₀
    have tu : u ∈ Icc (0:ℝ) 1 := ⟨(tau_unit l₀).1.trans w.1,w.2.trans (tau_unit h₀).2⟩
    obtain ⟨f,g⟩ := Bool.and_eq_true_iff.mp a.2
    exact pack_ok (repeat_ok j (Road.get_ok p l₀ f)) (repeat_ok j (Road.get_ok p h₀ g))
      (step_offset p (step_rep p j (Road.ordered p r _ (tau_unit l₀) u tu w.1)))
      (step_offset p (step_rep p j (Road.ordered p r u tu _ (tau_unit h₀) w.2)))
  | line b =>
    rcases m with ⟨rfl,u,v⟩|⟨n,u,v,rfl⟩
    · exact stow_ok (cases_ok (f:=fun i => repeatB j (b.single i)) u v (repeat_ok j (Beam.base_ok p b)))
    · exact stow_ok (cases_ok (f:=fun i => repeatB j (b.single i)) u v (repeat_ok j (Beam.single_ok p b n)))
  | extras =>
    obtain ⟨i,m,rfl⟩ := m
    have t : extraU i.val = extraB i := by
      unfold extraU
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    exact stow_ok (cases_ok (f:=fun i => repeatB j (extraU i)) m.1 m.2 (by
      rw [t];exact repeat_ok j (extra_ok p i)))
#print axioms encloses
end PartID

end DT.Tiles25

