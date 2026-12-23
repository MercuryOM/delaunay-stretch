import Dual
namespace DT
noncomputable section
abbrev Windows := List (ℝ × ℝ)
def cost : Windows → ℝ
  | [] => 0
  | (l,r)::xs => cost xs + (r-l)
def cut (l r x : ℝ) : ℝ := if x ≤ l then x else if x ≤ r then l else x-(r-l)
def compress : Windows → ℝ → ℝ
  | [] => id
  | (l,r)::xs => fun x => cut (compress xs l) (compress xs r) (compress xs x)

def Ordered (xs : Windows) := ∀ p ∈ xs, p.1 ≤ p.2
theorem bound (xs : Windows) (ord : Ordered xs) (a b : ℝ) (ab : a ≤ b) :
    compress xs a ≤ compress xs b ∧ compress xs b - compress xs a ≤ b-a ∧
    b-a ≤ compress xs b - compress xs a + cost xs := by
  induction xs generalizing a b with
  | nil => simp [compress,cost,ab]
  | cons p xs ih =>
    obtain ⟨l,r⟩ := p
    have lr : l ≤ r := ord (l,r) (by simp)
    have t := ih (fun p h => ord p (List.mem_cons_of_mem _ h))
    obtain ⟨_,_,_⟩ := t a b ab
    obtain ⟨_,_,_⟩ := t l r lr
    simp only [compress,cost,cut]
    split_ifs <;> refine ⟨?_,?_,?_⟩
    all_goals linarith

theorem collapse (xs : Windows) (ord : Ordered xs) (a b : ℝ)
    (hit : ∃ p ∈ xs, p.1 ≤ a ∧ a ≤ p.2 ∧ p.1 ≤ b ∧ b ≤ p.2) :
    compress xs a = compress xs b := by
  obtain ⟨p,mem,al,ar,bl,br⟩ := hit
  induction xs with
  | nil => simp at mem
  | cons q xs ih =>
    obtain ⟨l,r⟩ := q
    have t : Ordered xs := fun p h => ord p (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp mem with eq|tail
    · subst p
      have h1 := (bound xs t _ _ al).1
      have h2 := (bound xs t _ _ ar).1
      have h3 := (bound xs t _ _ bl).1
      have h4 := (bound xs t _ _ br).1
      simp only at h1 h2 h3 h4
      simp only [compress,cut]
      split_ifs <;> linarith
    · simp only [compress,ih t tail]

def Safe (h : P → ℝ) (e : ℝ) (xs : Windows) (x y : P) : Prop :=
  h y-h x ≤ (1+e)*dist x y ∨
    ∃ p ∈ xs, p.1 ≤ h x ∧ h x ≤ p.2 ∧ p.1 ≤ h y ∧ h y ≤ p.2

theorem compressed_edge {h : P → ℝ} {e : ℝ} {xs : Windows} {x y : P}
    (pos : 0 < e) (ord : Ordered xs) (safe : Safe h e xs x y) :
    compress xs (h y)-compress xs (h x) ≤ (1+e)*dist x y := by
  have nn := mul_nonneg (show 0 ≤ 1+e by linarith) (dist_nonneg (x:=x) (y:=y))
  rcases safe with good|hit
  · rcases le_total (h x) (h y) with le|le
    · exact (bound xs ord _ _ le).2.1.trans good
    · linarith [(bound xs ord _ _ le).1]
  · rw [collapse xs ord _ _ hit,sub_self]
    exact nn

theorem limit_witness {U : ℝ} (hu : 1 ≤ U) (T : ℕ → Mesh) (a b : P)
    (ends : ∀ n, a ∈ (T n).sites ∧ b ∈ (T n).sites) (ne : a ≠ b)
    (h : P → ℝ) (cal : h b - h a = U * dist a b)
    (control : ∀ e : ℝ, 0 < e → ∃ xs : Windows, Ordered xs ∧ cost xs ≤ e * dist a b ∧
      ∀ x y : ℕ → P, (∀ n, (T n).edge (x n) (y n)) → ∃ n, Safe h e xs (x n) (y n)) :
    Witnesses U := by
  classical
  apply from_approx hu
  intro e he
  obtain ⟨xs,ord,budget,ok⟩ := control e he
  have uniform : ∃ n, ∀ x y, (T n).edge x y → Safe h e xs x y := by
    by_contra! bad
    choose x y edge hfail using bad
    obtain ⟨n,hn⟩ := ok x y edge
    exact hfail n hn
  obtain ⟨n,hn⟩ := uniform
  refine ⟨T n,a,(ends n).1,b,(ends n).2,ne,fun p => compress xs (h p),
    fun x y edge => compressed_edge he ord (hn x y edge),?_⟩
  have dir : h a ≤ h b := by
    linarith [mul_nonneg (show 0 ≤ U by linarith) (dist_nonneg (x:=a) (y:=b))]
  linarith [(bound xs ord _ _ dir).2.2]
#print axioms limit_witness
end
end DT
