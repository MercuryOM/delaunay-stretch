import Shared
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

open DT.Lean18R

theorem shift_bound (s b : Step) (u v : ℝ) (p : Pair)
    (ht : ∀ i, advance s p i = p i + s.rail i)
    (room : |advance s p true - advance s p false + u| ≤ s.gate) (net : u+v ≤ 0) :
    ∀ i, advance b (advance s p) i ≤ advance (trimArc b false v) (advance (trimArc s false u) p) i := by
  obtain ⟨l,r⟩ := abs_le.mp room
  have x : advance (trimArc s false u) p true = advance s p true := by
    simp only [advance,trimArc,Bool.true_eq_false,ite_false,ite_true,Bool.not_true]
    rw [min_eq_left (by linarith [ht true,ht false] : p true + s.rail true ≤ p false+(s.rail false-u)+s.gate)]
    exact (ht true).symm
  have y : advance (trimArc s false u) p false = advance s p false-u := by
    change min (p false+(s.rail false-u)) (p true+s.rail true+s.gate) = _
    rw [min_eq_left (by linarith [ht true,ht false])]
    linarith [ht false]
  have rail (i : Bool) : advance s p i + b.rail i ≤ advance (trimArc s false u) p i + (trimArc b false v).rail i := by
    cases i <;> simp [trimArc] at x y ⊢ <;> linarith
  exact fun i => min_le_min (rail i) (add_le_add_left (rail (!i)) _)

theorem price_bound (xs ys : List Step) (s b : Step) {u v : ℝ}
    (ht : ∀ i, advance s (finish xs (flat 0)) i = finish xs (flat 0) i + s.rail i)
    (room : |advance s (finish xs (flat 0)) true - advance s (finish xs (flat 0)) false + u| ≤ s.gate)
    (net : u+v ≤ 0) : price (xs++s::b::ys) ≤ price (bothTrim xs s b ys u v) := by
  have a := finish_mono ys (shift_bound s b u v _ ht room net)
  unfold price bothTrim
  rw [paste,paste]
  exact min_le_min (a true) (a false)

theorem total_change (xs ys : List Step) (s b : Step) (u v : ℝ) :
    total (bothTrim xs s b ys u v) = total (xs++s::b::ys) - (u+v)/2 := by
  simp [total,bothTrim,trimArc];ring

variable {p q z : Sites} {xs ys : List Step} {d : DiskData p q} {e : DiskData q z} {U : ℝ}

lemma bend_drop (h : Touch d) :
    ∀ᶠ t in 𝓝 (0:ℝ), t ≠ 0 → dropAt d t + dropAt d (-t) < 0 := by
  filter_upwards [bend (half_toll_pos_of_splitGate h.hp) (half_toll_pos_of_splitGate h.hq) h.angles] with t ht
  intro ne
  have k := ht ne
  unfold lenAt at k
  simp only [dropAt,radiusAt,sub_neg_eq_add]
  linarith

lemma drop_cont (h : Touch d) : ContinuousAt (dropAt d) 0 := by
  have a := h.rcont
  unfold dropAt
  fun_prop

lemma drop_zero (d : DiskData p q) : dropAt d 0 = 0 := by simp [dropAt,radiusAt]

theorem same_bound (adj : Adj xs ys d e) (a : Touch d) (b : Touch e)
    (w : Worst U (xs++d.cost::e.cost::ys)) (lo : Loose xs d.cost) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ dropAt d t + dropAt e (-t) := by
  obtain ⟨run,mn,gt,bal,mx⟩ := w
  let p := finish xs (flat 0)
  let x := advance d.cost p true - advance d.cost p false
  have room := (show ContinuousAt (fun t => |x+dropAt d t|) 0 from
    (continuousAt_const.add (drop_cont a)).abs).eventually
    (gt_mem_nhds (show |x + dropAt d 0| < d.cost.gate by rw [drop_zero,add_zero];exact lo))
  filter_upwards [room,same_measured adj a b] with t r m
  by_contra! net
  obtain ⟨cs,m,o⟩ := m
  have more := price_bound xs ys d.cost e.cost (balanced_tight_at run bal) r.le net.le
  have bad := gt.trans_le more
  have strict := minimal_bad_strict mn.1 m o (by simpa using bad)
    (fun L R ss c l => mn.2 L R ss c (by simpa [bothTrim] using l))
  have len : (bothTrim xs d.cost e.cost ys (dropAt d t) (dropAt e (-t))).length =
      (xs++d.cost::e.cost::ys).length := by simp [bothTrim]
  have eq := max_balanced strict (by rw [len];exact mn) bad
    (fun u h hu => (mx u h (hu.trans len)).trans more)
  have back := mx _ strict len
  rw [total_change] at eq
  linarith

theorem same_impossible (adj : Adj xs ys d e) (a : Touch d) (b : Touch e)
    (w : Worst U (xs++d.cost::e.cost::ys)) (lo : Loose xs d.cost) : False := by
  have h := same_bound adj a b w lo
  have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) :=
    by simpa using (show ContinuousAt (fun t : ℝ => -t) 0 by fun_prop).tendsto
  have bad : ∀ᶠ t in 𝓝[≠] (0:ℝ), False := by
    filter_upwards [nhdsWithin_le_nhds h,nhdsWithin_le_nhds (neg.eventually h),
      nhdsWithin_le_nhds (bend_drop a),nhdsWithin_le_nhds (bend_drop b),self_mem_nhdsWithin] with t u v k l ne
    rw [neg_neg] at v
    linarith [k ne,l ne]
  exact bad.exists.choose_spec
#print axioms same_impossible

end
end DT.Turn

