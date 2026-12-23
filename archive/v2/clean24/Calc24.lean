import Horner24
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper DT.Int22
namespace DT.Fast24

structure Formula where
  d₀ : L
  d₁ : L
  f₀ : L
  f₁ : L
  n₀ : L
  n₁ : L
structure Window where
  ang : Seg
  dir : Seg
  ht : Seg

def R : ℕ := 10^30
def Q : ℕ := 10^18
def PI : ℤ := 1570796326794896619231321691640
def INV : ℤ := 636619772367581343075535053490
def SA : L := [247813, 1570796326794896619231175941372, 14268822353, -645964097506246254211270469006, 11465552312783, 79692626246166900098772340036, 1225671706093452, -4681754135326012426265992441, 32174967095280203, 160441184680557150551723514, 273180258506411253, -3598843780963835314025174, 858951665064182438, 56920659576076129251891, 1054021081881197902, -669621743044093361625, 495493162534253970, 5836857183344959013, 79636347293210817, -63357197884398412, 3126340951859268]
def ZA : L := [107353, -96745207, 2467401100272339654723122613252, -864833788661, -2029356063208384081683839180049, -534422126064684, 667631384427301750176478032033, -65358845086527075, -117665315178993825506337619353, -2398491769690596049, 12903445704940767445233706433, -32707037491151889177, -964787068024942594015953064, -186541325163676659204, 52319380427645136580950414, -472531239907676721445, -2150976655461519710989065, -538999264229403221967, 69817602849016364519722, -266384997887167317660, -1670176939388781089036, -49971557918590199866, 51990622455040749625, -2197349154346173955, -628985277511299798, 58104671221457832]
def SX : L := [0, 1570796326794896619231321107110, 0, -645964097506246253655615105217, 0, 79692626246167045114846715075, 0, -4681754135318688012393404484, 0, 160441184787359115358695067, 0, -3598843235208787060428785, 0, 56921729210079144442262, 0, -668803493032667787348, 0, 6066914166422919549, 0, -43754553100336954, 0, 250333743765853]
def CX : L := [1000000000000000000000000000000, 0, -1233700550136169827354310934676, 0, 253669507901048013636524617554, 0, -20863480763352960872044063877, 0, 919260274839426568148770040, 0, -25202042373060524840944211, 0, 471087477881488605695184, 0, -6386603082932133729802, 0, 65659629674862985141, 0, -529438369663950471, 0, 3436578655653409, 0, -17893804117363]
def ZX : L := [1000000000000000000000000000000, 0, -2467401100272339654708622594369, 0, 2029356063208384109092485145422, 0, -667631384427294747936745957152, 0, 117665315179446602253324105943, 0, -12903445695007029812451180040, 0, 964787154701960183914796438, 0, -52319052462416664306525518, 0, 2151534793496648830152862, 0, -69394762266113573223878, 0, 1802365326041952494195, 0, -38503452365965989318, 0, 688366265797801740, 0, -10418562500193634, 0, 125677861172620]

def up : Code := frac 159349859 100000000
def credit : Code := frac 1 100000000
def invL : Code := frac INV R
def halfL : Code := frac PI R
def tenth : Code := frac 15 100
def phase (r : Radix) (l : L) (x : Code) := divide (pol r x l) R
def wtQ (r : Radix) (l : L) (x : Code) := divide (pol r x l) Q
def affine (r : Radix) (l h : L) (t w : Code) :=
  add r (wtQ r l w) (times t (wtQ r h w))
def shift (r : Radix) (s : ℤ) (u : Code) :=
  sub r u (scaleZ s (times invL (phase r SA u)))
def sideP (r : Radix) (q : Formula) (s : ℤ) (u x y : Code) : Code :=
  let w := add r u (scaleZ s x)
  let t := shift r s u
  let D := affine r q.d₀ q.d₁ t w
  let F := affine r q.f₀ q.f₁ t w
  let N := sub r (times (affine r q.n₀ q.n₁ u w) (phase r SA u))
    (times (scaleZ s (wtQ r q.n₁ w)) (times invL (phase r ZA u)))
  let A := sub r (sub r (times (scaleZ s (add r (scalar 1) (scaleZ s y))) (pp r u x y))
    (scalar 1)) (times up (phase r SX x))
  sub r (add r (sub r (times D A) (times (scaleZ s (phase r CX x)) F))
    (times (times (scaleZ s N) (phase r ZX x)) (sub r (scalar 1) (scaleZ s y)))) credit
def posP (r : Radix) (q : Formula) (u x : Code) : Code :=
  let D := affine r q.d₀ q.d₁ (shift r 1 u) (add r u x)
  let bar := times (times tenth (add r (add r (scalar 1) x) (times tenth u)))
    (sub r (sub r (scalar 1) x) (times (frac 6 10) u))
  sub r (sub r D bar) credit

def tinyD (r : Radix) (u x y : Code) : Code :=
  add r (pp r u x y) (frac 1 10)
def tinyV (r : Radix) (u x : Code) : Code :=
  sub r (frac 115 100) (pp r u x (scalar 1))
def tinyY (r : Radix) (u x y : Code) : Code :=
  let c := add r (phase r CX x) (frac 1 1000)
  let b := sub r (scaleZ 2 (pp r u x (scalar 1))) (scalar 1)
  let w := sub r (scaleZ (-1) x) u
  let a := add r (scalar 1) (times (sub r (scalar 1) y) (pp r (scalar 0) w y))
  let d := times halfL u
  sub r (sub r (add r (times c (sub r b a))
    (times d (sub r up (times (phase r SX x) b)))) (scaleZ 26 (times d d))) credit

def loc (r : Radix) (I : Window) (f : Code → Code → Code → Code) : Code :=
  f (seg r first I.ang) (seg r second I.dir) (seg r third I.ht)
def tinyBox : Window := ⟨⟨0,1,400⟩,⟨-1,1,1⟩,⟨-1,1,1⟩⟩
def yRun (w : ℕ) (I : Window) (q : Formula) (s : ℤ) :=
  loc (radix w) I (sideP (radix w) q s)
def dRun (w : ℕ) (I : Window) (q : Formula) :=
  loc (radix w) I (fun u x _ => posP (radix w) q u x)

end DT.Fast24
