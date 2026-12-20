import Rails25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open DT.Lean23M
def hull (a b : Iv) : Iv := ⟨min a.lo b.lo, max a.hi b.hi⟩
def fuse (a b : Room) : Room := (hull a.1 b.1,hull a.2.1 b.2.1,hull a.2.2 b.2.2)
lemma hull_l {a : Iv} (b : Iv) {x : ℝ} (e : a.mem x) : (hull a b).mem x := by
  refine ⟨le_trans ?_ e.1,le_trans e.2 ?_⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_left a.lo b.lo) SR_pos.le
  · exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_left a.hi b.hi) SR_pos.le
lemma hull_r (a : Iv) {b : Iv} {x : ℝ} (e : b.mem x) : (hull a b).mem x := by
  rw [show hull a b = hull b a by simp [hull,min_comm,max_comm]];exact hull_l a e
lemma fuse_l {a : Room} (b : Room) {x : Site} (e : a.mem x) : (fuse a b).mem x :=
  ⟨hull_l _ e.1,hull_l _ e.2.1,hull_l _ e.2.2⟩
lemma fuse_r (a : Room) {b : Room} {x : Site} (e : b.mem x) : (fuse a b).mem x :=
  ⟨hull_r _ e.1,hull_r _ e.2.1,hull_r _ e.2.2⟩
def sine (a : Iv) : Iv := hull a.sinMacPos a.sinMacNeg
lemma sine_ok {a : Iv} {x : ℝ} (e : a.mem x) : (sine a).mem (sin x) := by
  rcases le_total 0 x with k|k
  · exact hull_l _ (Iv.mem_sinMacPos k e)
  · exact hull_r _ (Iv.mem_sinMacNeg k e)
def hub (u : Iv) : Room :=
  let a := (Sqr.mul XIv).mul u
  centerB (sine a,a.cosMac,a)
lemma hub_ok (p : Plan) {u : Iv} {t : ℝ} (k : u.mem t) :
    (hub u).mem (offset p (centralArcPt p.X t,centralArcLabel p.X t)) := by
  have m := Iv.mem_mul (Iv.mem_mul mem_two (mem_X p)) k
  apply center_ok
  change _ ∧ _ ∧ _
  simp only [centralArcPt,unitVec,vec2,cos_pi_div_two_sub,sin_pi_div_two_sub,centralArcLabel]
  exact ⟨sine_ok m,Iv.mem_cosMac m,m⟩

def lowIv := intervalG.sub BI
def highIv := intervalH.neg.sub ((intervalH.add intervalG).add BI)
lemma low_ok (p : Plan) : lowIv.mem p.low := Iv.mem_sub (goodG p).2.2 (mem_B p)
lemma high_ok (p : Plan) : highIv.mem p.high := by
  have m : p.α = p.H+p.G+p.B := by unfold Plan.α Plan.H hOf; ring
  rw [Plan.high,m]
  exact Iv.mem_sub (Iv.mem_neg (goodH p).2.2)
    (Iv.mem_add (Iv.mem_add (goodH p).2.2 (goodG p).2.2) (mem_B p))

def arcB (u : Iv) : Room :=
  let a := (highIv.sub lowIv).mul (One.sub u)
  let c := highIv.cosMac
  let s := sine highIv
  let w := a.cosMac.sub One
  let g := sine a
  (exitCB.1.add (RIv.mul ((c.mul w).add (s.mul g))),
   exitCB.2.1.add (RIv.mul ((s.mul w).sub (c.mul g))),
   exitCB.2.2.sub (RIv.mul a))

lemma arc_eq (p : Plan) (t : ℝ) :
    let a := (p.high-p.low)*(1-t)
    let s := offset p (Road.atN p .arc t)
    let q := offset p p.exitSite
    s.1 0 = q.1 0 + p.R*(cos p.high*(cos a-1)+sin p.high*sin a) ∧
    s.1 1 = q.1 1 + p.R*(sin p.high*(cos a-1)-cos p.high*sin a) ∧
    s.2 = q.2 - p.R*a := by
  dsimp only [Road.atN,Road.atRaw,Road.lo,Road.hi]
  rw [← Lean23L.turn_high_eq_exitSite p]
  rw [show blend p.low p.high t = p.high-(p.high-p.low)*(1-t) by unfold blend;ring]
  simp only [offset,switchArcPt,switchArcLabel,unitVec,vec2,PiLp.add_apply,PiLp.sub_apply,
    PiLp.smul_apply,smul_eq_mul,cos_sub,sin_sub, ↓reduceIte,show (1:Fin 2) ≠ 0 by decide]
  constructor
  · ring
  constructor <;> ring

lemma arc_ok (p : Plan) {u : Iv} {t : ℝ} (k : u.mem t) :
    (arcB u).mem (offset p (Road.atN p .arc t)) := by
  have a := Iv.mem_mul (Iv.mem_sub (high_ok p) (low_ok p)) (Iv.mem_sub mem_one k)
  have c := Iv.mem_cosMac (high_ok p)
  have s := sine_ok (high_ok p)
  have w := Iv.mem_sub (Iv.mem_cosMac a) mem_one
  have g := sine_ok a
  obtain ⟨x,y,z⟩ := exit_ok p
  obtain ⟨hx,hy,hz⟩ := arc_eq p t
  simp only [Box.mem,hx,hy,hz]
  exact ⟨Iv.mem_add x (Iv.mem_mul (R_mem p) (Iv.mem_add (Iv.mem_mul c w) (Iv.mem_mul s g))),
    Iv.mem_add y (Iv.mem_mul (R_mem p) (Iv.mem_sub (Iv.mem_mul s w) (Iv.mem_mul c g))),
    Iv.mem_sub z (Iv.mem_mul (R_mem p) a)⟩

def Road.get (r : Road) (n : ℕ) : Room :=
  match r with
  | .cent => hub (ivAt n)
  | .arc => arcB (ivAt n)
  | .top => trackBox false true n
  | .bot => trackBox false false n
  | .shortT => trackBox true true n
  | .shortB => trackBox true false n
  | .apex => topCB
def Road.ready (r : Road) (n : ℕ) : Bool :=
  match r with
  | .top | .bot => inPanel (trackArg false n)
  | .shortT | .shortB => inPanel (trackArg true n)
  | _ => true
lemma Road.get_ok (p : Plan) {r : Road} {n : ℕ} (m : n ≤ cap) (v : r.ready n = true) :
    (r.get n).mem (offset p (Road.atN p r (tau n))) := by
  cases r with
  | cent =>
    simp only [Road.atN,Road.lo,Road.hi,Road.atRaw,blend,sub_zero,one_mul,zero_add]
    exact hub_ok p (tau_mem n)
  | arc => exact arc_ok p (tau_mem n)
  | top => exact track_long_ok p true m v
  | bot => exact track_long_ok p false m v
  | shortT => exact track_short_ok p true m v
  | shortB => exact track_short_ok p false m v
  | apex => exact top_ok p
#print axioms Road.get_ok

end DT.Tiles25

