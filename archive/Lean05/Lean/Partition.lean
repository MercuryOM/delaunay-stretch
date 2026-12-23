import Cell
open Real
namespace DT.Ladder
noncomputable section

variable {p q r : Port} {i j : Bool} {U : ℝ} {xs ys : List Step}

def Port.g (p : Port) := dist (p.pt true) (p.pt false)
theorem Port.gate (p : Port) : Gate p.lab p.g := by
  intro k
  cases k
  · exact p.pay true false
  · simpa [Port.g,dist_comm] using p.pay false true

def Cell.step (d : Cell p q) : Step := ⟨d.b,q.g⟩
theorem Cell.across (d : Cell p q) : Across d.step p.lab q.lab :=
  ⟨q.gate,d.forward⟩

theorem Cell.order (d : Cell p q) (m : Mark p i) (n : Mark q j) :
    p.pt i 0 ≤ q.pt j 0 := by
  rcases d.left_or_right m with a|a
  · rw [a]
    rcases d.right_or_left n with b|b
    · rw [b];exact d.lr
    · rw [b]
  rcases d.last j n.1 with z|c
  · have pj := d.start_point j (by linarith [d.ha j,d.hb j])
    have le := m.2 j (by rw [pj];exact d.l0)
    rw [← d.still j (by linarith [d.ha j,d.hb j])]
    exact le
  · rw [d.finish_point j c,a]

def Excess (U : ℝ) (p q : Port) (i j : Bool) :=
  U*(q.pt j 0-p.pt i 0) < q.lab j-p.lab i

-- Mode false accepts arbitrary joints, true requires strict internal gates.
inductive Strand (strictMode : Bool) : List Step → Port → Port → Prop
| single {p q : Port} (d : Cell p q) : Strand strictMode [d.step] p q
| cons {p q r : Port} {ss : List Step} (d : Cell p q) :
    (strictMode = true → OpenPort q) → Strand strictMode ss q r →
    Strand strictMode (d.step::ss) p r

theorem factor (chain : Strand false xs p q) :
    Strand true xs p q ∨
    ∃ (a b : List Step) (r : Port) (k : Bool),
      xs=a++b ∧ Strand false a p r ∧ Strand false b r q ∧ Mark r k := by
  induction chain with
  | single d => exact .inl (.single d)
  | @cons p q r ss d _ tail ih =>
    rcases pick q with clear|⟨k,cut⟩
    · rcases ih with openTail|⟨a,b,s,k,e,x,y,c⟩
      · exact .inl (.cons d (fun _ => clear) openTail)
      · exact .inr ⟨d.step::a,b,s,k,by rw [e];rfl,.cons d (by simp) x,y,c⟩
    · exact .inr ⟨[d.step],ss,q,k,rfl,.single d,tail,cut⟩

theorem Strand.nonempty {t : Bool} (s : Strand t xs p q) : xs ≠ [] := by
  cases s <;> simp

theorem Strand.run {t : Bool} (s : Strand t xs p q) : Run xs p.lab q.lab := by
  induction s with
  | single d => exact .cons d.across (.nil _)
  | cons d _ _ ih => exact .cons d.across ih

theorem extract (hu : π/2 ≤ U) (chain : Strand false xs p q)
    (l : Mark p i) (rgt : Mark q j) (bad : Excess U p q i j) :
    ∃ (ys : List Step) (a b : Port) (u v : Bool),
      2 ≤ ys.length ∧ ys.length ≤ xs.length ∧ Strand true ys a b ∧
      Mark a u ∧ Mark b v ∧ Excess U a b u v ∧
      (ys = xs ∨ ys.length < xs.length) := by
  induction xs using WellFounded.induction (measure (fun s : List Step => s.length)).wf
    generalizing p q i j with
  | h xs ih =>
    rcases factor chain with whole|⟨a,b,m,k,e,f,g,c⟩
    · have two : 2 ≤ xs.length := by
        cases whole with
        | single d =>
          have le := d.short_run l rgt
          have sign := sub_nonneg.mpr (d.order l rgt)
          exact (not_lt_of_ge (le.trans (mul_le_mul_of_nonneg_right hu sign)) bad).elim
        | cons d _ tail => have := List.length_pos_iff.mpr tail.nonempty;simp;omega
      exact ⟨xs,p,q,i,j,two,le_rfl,whole,l,rgt,bad,.inl rfl⟩
    · have A := List.length_pos_iff.mpr f.nonempty
      have B := List.length_pos_iff.mpr g.nonempty
      have ha : a.length < xs.length := by rw [e,List.length_append];omega
      have hb : b.length < xs.length := by rw [e,List.length_append];omega
      by_cases left : Excess U p m i k
      · obtain ⟨ys,p',q',i',j',two,len,s,x,y,z,_⟩ := ih a ha f l c left
        exact ⟨ys,p',q',i',j',two,(len.trans ha.le),s,x,y,z,.inr (len.trans_lt ha)⟩
      · have right : Excess U m q k j := by
          unfold Excess at *;linarith
        obtain ⟨ys,p',q',i',j',two,len,s,x,y,z,_⟩ := ih b hb g c rgt right
        exact ⟨ys,p',q',i',j',two,(len.trans hb.le),s,x,y,z,.inr (len.trans_lt hb)⟩
#print axioms factor
#print axioms extract
end
end DT.Ladder
