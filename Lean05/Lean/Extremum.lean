import Pieces
open Filter Topology
namespace DT.Ladder
noncomputable section

def Boxed (B : ℝ) (s : Step) :=
  s.gate ∈ Set.Icc 0 B ∧ ∀ i, s.rail i ∈ Set.Icc 0 B

theorem compact_step {B : ℝ} {s : ℕ → Step} (h : ∀ n, Boxed B (s n)) :
    ∃ z, Boxed B z ∧ ∃ j : ℕ → ℕ, StrictMono j ∧ Converges (s ∘ j) z := by
  let box := Set.Icc (0:ℝ) B
  have ck : IsCompact box := isCompact_Icc
  obtain ⟨⟨g,u,v⟩,⟨hg,hu,hv⟩,j,st,c⟩ := (ck.prod (ck.prod ck)).tendsto_subseq
    (x:=fun n => ((s n).gate,(s n).rail true,(s n).rail false))
    (fun n => ⟨(h n).1,(h n).2 true,(h n).2 false⟩)
  let f := (g,u,v)
  refine ⟨⟨fun i => if i then u else v,g⟩,⟨hg,?_⟩,j,st,(continuous_fst.tendsto f).comp c,?_⟩
  · intro i; cases i
    · exact hv
    · exact hu
  · intro i; cases i
    · exact (continuous_snd.tendsto (u,v)).comp ((continuous_snd.tendsto f).comp c)
    · exact (continuous_fst.tendsto (u,v)).comp ((continuous_snd.tendsto f).comp c)

theorem compact_tracks {B : ℝ} {N : ℕ} (seq : ℕ → List Step)
    (len : ∀ n, (seq n).length = N) (bounds : ∀ n, ∀ s ∈ seq n, Boxed B s) :
    ∃ xs, xs.length = N ∧ (∀ s ∈ xs, Boxed B s) ∧
      ∃ j : ℕ → ℕ, StrictMono j ∧ Tracks (seq ∘ j) xs := by
  induction N generalizing seq with
  | zero =>
    have hz : seq = fun _ => [] := funext fun n => List.length_eq_zero_iff.mp (len n)
    subst seq
    exact ⟨[],rfl,by simp,id,strictMono_id,.nil⟩
  | succ N ih =>
    have nz (n) : seq n ≠ [] := by intro h; have := len n; simp [h] at this
    let a := fun n => (seq n).head (nz n)
    have box (n) : Boxed B (a n) := bounds n _ (List.head_mem (nz n))
    obtain ⟨z,hz,k,hk,kg,kr⟩ := compact_step box
    obtain ⟨xs,lx,bx,j,hj,t⟩ := ih (fun n => (seq (k n)).tail)
      (by intro n; simp [len])
      (fun n s h => bounds _ s (List.mem_of_mem_tail h))
    refine ⟨z::xs,by simp [lx],?_,k ∘ j,hk.comp hj,?_⟩
    · simpa using And.intro hz bx
    · have h : Converges (fun n => a (k (j n))) z :=
        ⟨kg.comp hj.tendsto_atTop,fun i => (kr i).comp hj.tendsto_atTop⟩
      have eq : seq ∘ (k ∘ j) = fun n => a (k (j n)) :: (seq (k (j n))).tail :=
        funext fun n => (List.cons_head_tail (nz (k (j n)))).symm
      rw [eq]
      exact .cons h t

theorem bounded_finish (B : ℝ) (xs : List Step) (h : ∀ s ∈ xs, Boxed B s)
    (p : Pair) (c : ℝ) (le : ∀ i, p i ≤ c) (i : Bool) :
    finish xs p i ≤ c + xs.length*B := by
  induction xs generalizing p c with
  | nil => simpa [finish] using le i
  | cons s ss ih =>
    have step (j : Bool) : advance s p j ≤ c+B :=
      (min_le_left _ _).trans (add_le_add (le j) ((h s (by simp)).2 j).2)
    have r := ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) _ _ step
    simp only [finish,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

-- Family F uses length-normalized chains. Boundaries may be classified
-- after passing to any further subsequence of the limiting cost data.
def Boundary (F : Set (List Step)) (L : Legal) (N : ℕ) :=
  ∀ (seq : ℕ → List Step) (xs : List Step), (∀ n, seq n ∈ F) →
    Tracks seq xs → xs ∈ F ∨ ∃ i j, Pieces L N 0 xs i j 1

theorem extremum {F : Set (List Step)} {L : Legal} {N : ℕ} {U B : ℝ}
    (hu : 1 ≤ U) (sm : SmallerBound L N U)
    (fixed : ∀ xs ∈ F, xs.length = N)
    (box : ∀ xs ∈ F, ∀ s ∈ xs, Boxed B s)
    (classify : Boundary F L N) (bad : ∃ xs ∈ F, U < price xs) :
    ∃ xs ∈ F, U < price xs ∧ ∀ ys ∈ F, price ys ≤ price xs := by
  obtain ⟨w,hw,gt⟩ := bad
  have bound : BddAbove (price '' F) := by
    refine ⟨0+(N:ℝ)*B,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    rw [← fixed s hs]
    exact (min_le_left _ _).trans (bounded_finish B s (box s hs) (flat 0) 0 (fun _ => le_rfl) true)
  have member : price w ∈ price '' F := ⟨w,hw,rfl⟩
  obtain ⟨u,_,conv,mem⟩ := exists_seq_tendsto_sSup ⟨_,member⟩ bound
  choose seq hf he using mem
  obtain ⟨xs,_,bx,j,hj,t⟩ := compact_tracks seq (fun i => fixed _ (hf i)) (fun i => box _ (hf i))
  have eq : price xs = sSup (price '' F) := tendsto_nhds_unique (price_limit t)
    ((conv.comp hj.tendsto_atTop).congr' (Eventually.of_forall fun n => (he (j n)).symm))
  have high := gt.trans_le (le_csSup bound member)
  rw [← eq] at high
  rcases classify _ _ (fun i => hf (j i)) t with legal|⟨i,k,parts⟩
  · refine ⟨xs,legal,high,fun ys hy => ?_⟩
    rw [eq]
    exact le_csSup bound ⟨ys,hy,rfl⟩
  · have := decomposed_bound parts hu sm (fun s h => (bx s h).1.1)
    linarith
#print axioms compact_tracks
#print axioms extremum
end
end DT.Ladder
