import Measured
open Real
namespace DT.Ladder
noncomputable section
variable {p q : Port} {xs : List Tile} {i j : Bool} {U : ℝ}

def Clean (xs : List Tile) := Strong xs ∧ (∀ t ∈ xs, Reduced t) ∧
  ∀ t ∈ xs, Rising t.src.pt t.dst.pt

theorem trim (hu : π/2 ≤ U) (chain : Tape false xs p q)
    (weak : Weak xs) (back : ∀ t ∈ xs, Back t)
    (l : Mark p i) (r : Mark q j) (bad : Excess U p q i j) :
    ∃ ys u v x y, Tape true ys u v ∧ Clean ys ∧ 2 ≤ ys.length ∧
      Mark u x ∧ Mark v y ∧ Excess U u v x y ∧
      (ys=xs ∨ ys.length < xs.length) := by
  obtain ⟨zs,u,v,x,y,sub,_,t,ml,mr,ex⟩ := isolate hu chain l r bad
  rcases erase_zero t (fun d hd => back d (sub.sublist.subset hd)) with same|⟨w,keep,run,red⟩
  · subst v
    have X := le_antisymm (ml.2 _ mr.1) (mr.2 _ ml.1)
    have E : u.pt x=u.pt y := by
      apply PiLp.ext;intro k;fin_cases k
      · exact X
      · exact ml.1.trans mr.1.symm
    have h := u.pay y x
    rw [E,dist_self] at h
    unfold Excess at ex
    rw [E,sub_self,mul_zero] at ex
    linarith
  have kept := keep.trans sub.sublist
  obtain ⟨ys,len,clean,strong,_,ok,drop⟩ :=
    compress_tape run (List.Pairwise.sublist kept weak) red
  have two : 2 ≤ ys.length := by
    cases clean with
    | single d =>
      exact (not_lt_of_ge ((d.cell.short_run ml mr).trans
        (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr (d.cell.order ml mr)))) ex).elim
    | cons d _ tail => have := List.length_pos_iff.mpr tail.ne;simp;omega
  refine ⟨ys,u,v,x,y,clean,⟨strong,ok,fun t ht => Tile.rise (ok t ht)⟩,two,ml,mr,ex,?_⟩
  rcases (len.trans kept.length_le).eq_or_lt with same|short
  · have le := kept.length_le
    exact .inl ((drop (by omega)).trans (kept.eq_of_length (by omega)))
  · exact .inr short

theorem tape_ends {a b : Tile} {mid : List Tile} (t : Tape true (a::(mid++[b])) p q) :
    p=a.src ∧ q=b.dst := by
  have front {z : Tile} {rest : List Tile} {x y : Port} (h : Tape true (z::rest) x y) :
      x=z.src := by cases h <;> rfl
  refine ⟨front t,?_⟩
  have last {w : List Tile} {u v : Port} (h : Tape true w u v) :
      w.getLast?.map Tile.dst = some v := by
    induction h with
    | single => simp
    | cons d ok tail ih => rw [List.getLast?_cons_of_ne_nil tail.ne];exact ih
  have h := last t
  rw [List.getLast?_cons_of_ne_nil (by simp),List.getLast?_concat] at h
  exact (Option.some.inj h).symm

-- Every untrimmed output is a list of labeled disks drawn from the
-- original data. The alternative gives a smaller normalized open block.
theorem classify_violation {cs : List ℝ} {ss : List Step} {u v : ℝ}
    (hu : π/2 ≤ U) (g : Measured ss cs (pole u) (pole v))
    (order : cs.Pairwise (· ≤ ·)) (fail : U*(v-u) < price ss) :
    (∃ ys a b, Tape true ys a b ∧ Clean ys ∧ ys.map Tile.bill = ss ∧
      a.pt = pole u ∧ b.pt = pole v) ∨
    (∃ a b mid, Tape true (a::(mid++[b])) a.src b.dst ∧ Clean (a::(mid++[b])) ∧
      Through (restore a b mid) (pole a.d.leftX) (pole b.d.rightX) ∧
      (restore a b mid).length < ss.length ∧
      U*(b.d.rightX-a.d.leftX) < price (restore a b mid)) := by
  have zero : Gate (flat 0) (toll (pole u)) := by intro i;simp [flat,toll,pole]
  obtain ⟨ts,hz,chain,cost,rank,back⟩ := get_tape g (flat 0) zero
  rw [← rank] at order
  have weak : Weak ts := List.pairwise_map.mp order
  let A := portOf (pole u) (flat 0) zero
  let B := portOf (pole v) (finish ss (flat 0)) hz
  have l : Mark A true := ⟨rfl,fun _ _ => le_rfl⟩
  have r : Mark B true := ⟨rfl,fun _ _ => le_rfl⟩
  have ex : Excess U A B true true := by
    change U*(v-u) < finish ss (flat 0) true - 0
    rw [sub_zero]
    exact fail.trans_le (min_le_left _ _)
  obtain ⟨ys,p,q,i,j,t,good,two,ml,mr,bad,result⟩ := trim hu chain weak back l r ex
  obtain ⟨a,b,mid,e,gt⟩ := lift_block t two ml mr bad
  subst ys
  obtain ⟨rfl,rfl⟩ := tape_ends t
  rcases result with same|lt
  · rw [← same] at chain cost
    have first {t : Tile} {rest : List Tile} {x y : Port} (h : Tape false (t::rest) x y) :
        x=t.src := by cases h <;> rfl
    have last {w : List Tile} {x y : Port} (h : Tape false w x y) :
        w.getLast?.map Tile.dst = some y := by
      induction h with
      | single => simp
      | cons d _ tail ih => rw [List.getLast?_cons_of_ne_nil tail.ne];exact ih
    have h := last chain
    rw [List.getLast?_cons_of_ne_nil (by simp),List.getLast?_concat] at h
    exact .inl ⟨_,_,_,t,good,cost,congrArg Port.pt (first chain).symm,
      congrArg Port.pt (Option.some.inj h)⟩
  · right
    have length : ts.length=ss.length := by rw [← cost,List.length_map]
    exact ⟨a,b,mid,t,good,restored t,
      by simpa only [restore,extend_length,List.length_map,← length] using lt,gt⟩
#print axioms trim
#print axioms classify_violation
end
end DT.Ladder
