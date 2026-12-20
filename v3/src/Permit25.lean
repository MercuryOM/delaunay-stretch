import Slope25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open DT.Lean15G
set_option maxHeartbeats 2000000
set_option linter.constructorNameAsVariable false

structure Skip where
  first : Bool
  last : Bool
  deriving Repr
def keep : Skip := ⟨false,false⟩
def apart : Skip := ⟨true,true⟩
noncomputable def baseSite (p : Plan) (first : Bool) : PartID → Site
 | .path r => Road.atRaw p r (if first then Road.lo p r else Road.hi p r)
 | .line b => Beam.origin p b
 | .extras => p.topSite

noncomputable def Source.pole (s : Source) (p : Plan) (first : Bool) :=
  p.rep s.shift (baseSite p first s.key)
def Eligible (p : Plan) (s : Source) (q : Skip) (x : Site) :=
  (q.first = true → x ≠ s.pole p true) ∧ (q.last = true → x ≠ s.pole p false)
def Cell.port (x : Cell) (p : Plan) (q : Skip) : Part :=
  {z | z ∈ x.set p ∧ Eligible p x.s q z}
def Partial (p : Plan) (u : Bool) (x y : Cell) (a b : Skip) :=
  Tiles p.built (available p u) (x.port p a) (y.port p b)

variable {p : Plan} {x y : Cell} {a b : Skip} {u : Bool}
lemma Partial.west (n : ℕ) (l : Partial p u (x.low n) y a b) (r : Partial p u (x.high n) y a b) :
    Partial p u x y a b := by
  rintro z ⟨k,m⟩
  rcases children p x n k with e|e
  · exact l _ ⟨e,m⟩
  · exact r _ ⟨e,m⟩
lemma Partial.east (n : ℕ) (l : Partial p u x (y.low n) a b) (r : Partial p u x (y.high n) a b) :
    Partial p u x y a b := by
  rintro z k w ⟨m,f⟩
  rcases children p y n m with e|e
  · exact l _ k _ ⟨e,f⟩
  · exact r _ k _ ⟨e,f⟩
lemma Partial.any (h : Joined p u x y) : Partial p u x y a b :=
  fun _ k _ v => h _ k.1 _ v.1
lemma Partial.endpoints {s t : Source} (h : Partial p u (root s) (root t) keep keep) : Won p u s t := by
  apply start
  exact fun _ k _ v => h _ ⟨k,by simp [Eligible,keep]⟩ _ ⟨v,by simp [Eligible,keep]⟩

lemma source_in {s : Source} (k : s.allowed u = true)
    {z : Site} (m : z ∈ s.key.all p) :
    (p.rep s.shift z).1 ∈ available p u := by
  apply loc_in p k
  refine ⟨p.rep s.shift z,?_,rfl⟩
  rw [← loc_eq]
  exact ⟨z,m,rfl⟩

def edgePerm (back : Bool) (q : Skip) (l h : ℕ) :=
  if back then q.first || decide (0 < l) else q.last || decide (h < cap)

lemma edge_ok {r : Road} {l h : ℕ} {s : Source} {t : ℝ}
    (e : s.key = .path r)
    (j : Eligible p s a (p.rep s.shift (Road.atN p r t)))
    (i : t ∈ Icc (tau l) (tau h)) (back : Bool) (k : edgePerm back a l h = true) (q : h ≤ cap) :
    if back then Road.lo p r < blend (Road.lo p r) (Road.hi p r) t
    else blend (Road.lo p r) (Road.hi p r) t < Road.hi p r := by
  have m := Road.active_pos p (r:=r)
  have g := sub_pos.mpr m
  cases back
  · have n : t < 1 := by
      simp only [edgePerm,Bool.false_eq_true,ite_false,Bool.or_eq_true,decide_eq_true_eq] at k
      rcases k with k|k
      · by_contra! z
        have w := le_antisymm (i.2.trans (tau_unit q).2) z
        exact j.2 k (by rw [w,Source.pole,e];simp [baseSite,Road.atN,blend])
      · exact i.2.trans_lt ((div_lt_div_of_pos_right (by exact_mod_cast k) SR_pos : tau h < tau cap).trans_eq tau1)
    change blend _ _ _ < _
    unfold blend;linarith only [mul_lt_mul_of_pos_left n g]
  · have n : 0 < t := by
      simp only [edgePerm,ite_true,Bool.or_eq_true,decide_eq_true_eq] at k
      rcases k with k|k
      · have nn : 0 ≤ t := (div_nonneg (Nat.cast_nonneg _) SR_pos.le).trans i.1
        exact nn.lt_of_ne (by intro w;exact j.1 k (by rw [← w,Source.pole,e];simp [baseSite,Road.atN,blend]))
      exact lt_of_lt_of_le (div_pos (by exact_mod_cast k) SR_pos) i.1
    exact lt_add_of_pos_right _ (mul_pos g n)

lemma rail_wind {r : Road} {x : Cell} (k : x.s.allowed u = true)
    (e : x.s.key = .path r) (v : x.ok = true) {z : Site} (m : z ∈ x.port p a) (back : Bool)
    (j : edgePerm back a x.l x.h = true) (y : Road.tangentOK x.l x.h r = true) :
    ∃ d, (signP back (flipP x.s.shift (Road.sector x.l x.h r))).mem d ∧
      Wind (available p u) z.1 d 0 := by
  obtain ⟨h,i⟩ := m
  rw [Cell.set,e] at h
  obtain ⟨_,⟨t,w,rfl⟩,rfl⟩ := h
  simp only [Cell.ok,e,PartID.limits,PartID.edge,Bool.and_eq_true,decide_eq_true_eq] at v
  have f := blend_mem (Road.le p r) (Road.limits v.1.1 v.1.2 w)
  have q := (Road.regular p (Road.tangent_has y) f).dup p x.s.shift
  refine ⟨_,signP_ok back (flipP_ok x.s.shift (Road.sector_mem p v.1.1 v.1.2 w y)),?_⟩
  refine q.wind f ?_ back (edge_ok e i w back j v.1.2)
  intro b hb
  apply source_in (p:=p) (s:=x.s) (z:=Road.atRaw p r b) k
  rw [e];exact ⟨b,hb,rfl⟩
#print axioms rail_wind

end DT.Tiles25

