import Coincident
namespace DT.Ladder
noncomputable section
def Back (t : Tile) := ∀ i, t.src.lab i ≤ t.dst.lab i + t.d.cost.rail i
def Weak (xs : List Tile) := xs.Pairwise (fun a b => a.d.x ≤ b.d.x)
def Strong (xs : List Tile) := xs.Pairwise (fun a b => a.d.x < b.d.x)
def Reduced (d : Tile) := ¬(∀ i, d.d.u i = d.d.v i)
def OldCenters (ys xs : List Tile) := ∀ t ∈ ys, ∃ s ∈ xs, t.d.x = s.d.x
variable {xs : List Tile} {p q : Port}

theorem tile_eq (t : Tile) (back : Back t) (no : ¬ Reduced t) : t.src=t.dst := by
  have H := Classical.not_not.mp no
  have sites : t.src.pt=t.dst.pt := by
    funext i
    rw [t.d.start,t.d.stop,H]
  have labels : t.src.lab=t.dst.lab := by
    funext i
    have z : t.d.cost.rail i=0 := by simp [DiskData.cost,H]
    linarith [back i,t.f.2 i]
  have eq (a b : Port) (u : a.pt=b.pt) (v : a.lab=b.lab) : a=b := by
    cases a;cases b;simp_all
  exact eq _ _ sites labels

theorem erase_zero (h : Tape true xs p q) (back : ∀ t ∈ xs, Back t) :
    p=q ∨ ∃ ys, ys.Sublist xs ∧ Tape true ys p q ∧ ∀ t ∈ ys, Reduced t := by
  induction h with
  | single d =>
    by_cases ok : Reduced d
    · exact .inr ⟨[d],List.Sublist.refl _,.single d,by simpa using ok⟩
    · exact .inl (tile_eq d (back d (by simp)) ok)
  | @cons d r ss op tail ih =>
    rcases ih (fun t ht => back t (List.mem_cons_of_mem _ ht)) with eq|⟨ys,sub,chain,all⟩
    · subst r
      by_cases ok : Reduced d
      · exact .inr ⟨[d],by simp,.single d,by simpa using ok⟩
      · exact .inl (tile_eq d (back d (by simp)) ok)
    · by_cases ok : Reduced d
      · exact .inr ⟨d::ys,sub.cons_cons _,.cons d op chain,by simpa using And.intro ok all⟩
      · have e := tile_eq d (back d (by simp)) ok
        exact .inr ⟨ys,sub.cons _,by rw [e];exact chain,all⟩

theorem combine (d t : Tile) (link : d.dst=t.src) (openD : OpenPort d.dst)
    (tie : d.d.x=t.d.x) (good : Reduced d) :
    ∃ u : Tile, u.src=d.src ∧ u.dst=t.dst ∧ u.d.x=d.d.x ∧ Reduced u := by
  cases d with
  | mk p m a h =>
    cases t with
    | mk n q b k =>
      change m=n at link
      subst n
      have split := a.stop_sign openD
      obtain ⟨c,x,eq⟩ := a.fuse b split tie
      have f : Across c.cost p.lab q.lab := by
        rw [eq]
        refine ⟨k.1,?_⟩
        intro i
        simp only [merge]
        linarith [h.2 i,k.2 i]
      refine ⟨⟨p,q,c,f⟩,rfl,rfl,x,?_⟩
      intro zero
      change ∀ i, c.u i=c.v i at zero
      apply good
      intro i
      change a.u i=a.v i
      have z : c.cost.rail i = 0 := by simp [DiskData.cost,zero]
      rw [eq] at z
      change a.r*(a.v i-a.u i)+b.r*(b.v i-b.u i)=0 at z
      have nn := mul_nonneg b.hr (sub_nonneg.mpr (b.order i))
      have pos : 0 < a.r := by
        rcases a.hr.eq_or_lt with e|e
        · have y := split.1
          rw [a.stop] at y
          simp [xyArc,← e] at y
        · exact e
      by_contra ne
      linarith [mul_pos pos (sub_pos.mpr (lt_of_le_of_ne (a.order i) ne))]
theorem replace_first {d u : Tile} {ss : List Tile} (h : Tape true (d::ss) p q)
    (eq : u.dst=d.dst) : Tape true (u::ss) u.src q := by
  cases h with
  | single =>
    rw [← eq]
    exact .single u
  | cons d op tail =>
    apply Tape.cons u
    · rw [eq];exact op
    · rw [eq];exact tail

theorem compress_tape (h : Tape true xs p q) (weak : Weak xs)
    (all : ∀ t ∈ xs, Reduced t) :
    ∃ ys, ys.length ≤ xs.length ∧ Tape true ys p q ∧ Strong ys ∧
      OldCenters ys xs ∧ (∀ t ∈ ys, Reduced t) ∧ (ys.length=xs.length → ys=xs) := by
  induction h with
  | single d => exact ⟨_,le_rfl,.single d,by simp [Strong],fun t ht => ⟨t,ht,rfl⟩,all,fun _ => rfl⟩
  | @cons d r ss op tail ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp weak
    obtain ⟨ys,len,t,st,old,red,drop⟩ := ih rest (fun z hz => all z (List.mem_cons_of_mem _ hz))
    cases ys with
    | nil => exact (t.ne rfl).elim
    | cons b bs =>
      have min : d.d.x ≤ b.d.x := by
        obtain ⟨z,hz,eq⟩ := old b (by simp)
        exact (first z hz).trans_eq eq.symm
      obtain ⟨small,sTail⟩ := List.pairwise_cons.mp st
      have ok := all d (by simp)
      rcases min.eq_or_lt with tie|lt
      · have link {x y : Port} (h : Tape true (b::bs) x y) : x=b.src := by cases h <;> rfl
        obtain ⟨u,start,stop,hx,gu⟩ := combine d b (link t) (op rfl) tie ok
        refine ⟨u::bs,by simp at len ⊢;omega,?_,?_,?_,?_,by simp at len ⊢;omega⟩
        · rw [← start]
          exact replace_first t stop
        · apply List.pairwise_cons.mpr
          exact ⟨fun z hz => by rw [hx,tie];exact small z hz,sTail⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|mem
          · exact ⟨d,by simp,hx⟩
          obtain ⟨a,ha,e⟩ := old z (List.mem_cons_of_mem _ mem)
          exact ⟨a,List.mem_cons_of_mem _ ha,e⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|mem
          · exact gu
          exact red _ (List.mem_cons_of_mem _ mem)
      · refine ⟨d::b::bs,by simpa using len,.cons d op t,?_,?_,by simpa using And.intro ok red,?_⟩
        · apply List.pairwise_cons.mpr
          refine ⟨?_,st⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl|mem
          · exact lt
          exact lt.trans (small _ mem)
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|mem
          · exact ⟨_,List.mem_cons_self,rfl⟩
          obtain ⟨a,ha,e⟩ := old z mem
          exact ⟨a,List.mem_cons_of_mem _ ha,e⟩
        · intro hlen
          exact congrArg (List.cons d) (drop (Nat.succ.inj hlen))
#print axioms compress_tape
#print axioms combine
#print axioms erase_zero
end
end DT.Ladder
