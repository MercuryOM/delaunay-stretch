import Frames21
import Geometry21
open Real Set DT DT.Anchored19 DT.Layer20 DT.Path19 DT.Lean13E
open scoped Classical
namespace DT.Radial21
noncomputable section

open DT.Lean20D
set_option maxRecDepth 4096

def swG : ℕ × ℕ := (57003765400000000000,57003765800000000000)
def swH : ℕ × ℕ := (56973209200000000000,56973209500000000000)
def rcI (w : ℕ × ℕ) : Iv := ⟨w.1,w.2⟩
def accepts (I : Iv) (w : ℕ × ℕ) : Bool :=
  decide (0 ≤ I.lo) && decide ((w.1:ℤ)*w.1 ≤ I.lo*S) && decide (I.hi*S ≤ (w.2:ℤ)*w.2)
def centerI (f : Frame) (w : ℕ × ℕ) (x : Iv) : Iv × Iv :=
  (f.a.sub ((rcI w).mul (Iv.cosMac x)),f.b.sub ((rcI w).mul (Iv.sinMacNeg x)))

lemma center_bounds {p : Plan} {z : ℝ} {x r : Iv} {f : Frame} {w : ℕ × ℕ}
    (m : z ∈ times p.X) (u : x.mem z) (fr : f.Holds p z) (hr : r.mem (p.s.r z))
    (h : accepts (r.sq.sub f.r.sq) w = true) :
    (centerI f w x).1.mem (p.s.O z 0) ∧ (centerI f w x).2.mem (p.s.O z 1) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  have k := Ioo_subset_Icc_self (valid m)
  have q := Iv.mem_sqrtWith w h.1.1 h.1.2 h.2 (Iv.mem_sub (Iv.mem_sq hr) (Iv.mem_sq fr.1))
  have a : (p.s.r z)^2 - rho p z^2 = (p.s.r z*p.s.c z)^2 := by
    rw [mul_pow,p.s.c_sq k];unfold rho;ring
  rw [a,sqrt_sq (mul_pos (p.s.hr_pos _ k) (p.s.c_pos k)).le] at q
  rw [(center m).1,(center m).2]
  exact ⟨Iv.mem_sub fr.2.2.1 (Iv.mem_mul q (Iv.mem_cosMac u)),
    Iv.mem_sub fr.2.2.2 (Iv.mem_mul q (Iv.mem_sinMacNeg (by linarith [m.2]) u))⟩

def Gbox := centerI (frame 15 intervalG) swG intervalG
def Hbox := centerI (frame 11 intervalH) swH intervalH
theorem Gok (p : Plan) : Gbox.1.mem (p.s.O p.G 0) ∧ Gbox.2.mem (p.s.O p.G 1) :=
  center_bounds (goodG p).1 (goodG p).2.2 (frameG p) (Lean21A.plan_rG_tight p) (w:=swG) (by rfl)
theorem Hok (p : Plan) : Hbox.1.mem (p.s.O p.H 0) ∧ Hbox.2.mem (p.s.O p.H 1) :=
  center_bounds (goodH p).1 (goodH p).2.2 (frameH p) (Lean21A.plan_rH_tight p) (w:=swH) (by rfl)

def e8 (a b : ℤ) : Iv := ⟨a*1000000000000,b*1000000000000⟩

theorem realized (p : Plan) : p.Data := by
  obtain ⟨a,b⟩ := Gok p
  obtain ⟨c,d⟩ := Hok p
  have x := Iv.mem_mono (J:=e8 39146903 39146923) a (by decide) (by decide)
  have y := Iv.mem_mono (J:=e8 (-28716680) (-28716660)) b (by decide) (by decide)
  have v := Iv.mem_mono (J:=e8 33388162 33388182) c (by decide) (by decide)
  have w := Iv.mem_mono (J:=e8 (-26674331) (-26674311)) d (by decide) (by decide)
  apply p.inputs
  · norm_num [Iv.mem,e8,QBox.mem,OG0Box,SR,S] at x ⊢;exact x
  · norm_num [Iv.mem,e8,QBox.mem,OG1Box,SR,S] at y ⊢;exact y
  · norm_num [Iv.mem,e8,QBox.mem,OH0Box,SR,S] at v ⊢;exact v
  · norm_num [Iv.mem,e8,QBox.mem,OH1Box,SR,S] at w ⊢;exact w
theorem layout (p : Plan) : p.Layout := p.geometry (realized p)
open DT.Lean13K DT.Lean16H DT.CoverageLedger
theorem defenses (p : Plan) : FourGuards p.pool p.E p.m :=
  Lean21H.fourGuards p (realized p)
#print axioms realized
#print axioms layout
#print axioms defenses
end
end DT.Radial21
