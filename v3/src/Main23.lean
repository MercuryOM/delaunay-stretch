import Real23
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper
open DT.Int22
namespace DT.Safe23
noncomputable section

variable {u z t : ℝ}

lemma ex (p : Cube) (r : L) : eval u z t (onX r p) = e u r * eval u z t p :=
  ev_times (readsM z t) u r p

lemma ey (p : Cube) (r : L) : eval u z t (onY r p) = e z r * eval u z t p := by
  induction p with
  | nil => simp [onY,eval,ev]
  | cons a p ih =>
    change mEval z t (times r a) + u*eval u z t (onY r p) =
      e z r * (mEval z t a + u*eval u z t p)
    rw [ih,show mEval z t (times r a) = e z r * mEval z t a from ev_times (e_reads t) z r a]
    ring
lemma ez (p : Cube) (r : L) : eval u z t (onZ r p) = e t r * eval u z t p := by
  induction p with
  | nil => simp [onZ,eval,ev]
  | cons a p ih =>
    change mEval z t (ytimes r a) + u*eval u z t (onZ r p) =
      e t r * (mEval z t a + u*eval u z t p)
    rw [ih,m_ytimes];ring

lemma plus_e (p q : Cube) :
    eval u z t (plus p q) = eval u z t p + eval u z t q := ev_plus (readsM z t) u p q
lemma scale_e (p : Cube) (r : ℤ) :
    eval u z t (DT.Int22.scale r p) = r * eval u z t p := ev_scale (readsM z t) u r p
lemma sub_e (p q : Cube) :
    eval u z t (sub p q) = eval u z t p - eval u z t q := by
  rw [sub,plus_e,scale_e];push_cast;ring
lemma unit_e : eval u z t unit = 1 := by simp [unit,eval,mEval,e,ev,ofZ]

lemma V_e (p : Cube) :
    eval u z t (V p) = E*outerV (1-2*t) (T p u z t) (-T (dt p) u z t/2) := by
  rw [V,plus_e,ez,ez]
  simp [outerV,outerW,T,e,y2,oy,ev,ofZ,E]
  ring
lemma N_e (p : Cube) :
    eval u z t (N p) = E*outerN (1-2*t) (T p u z t) (-T (dt p) u z t/2) := by
  rw [N,sub_e,ez]
  norm_num [outerN,T,e,ev,ofZ,E];ring
lemma H_e (p : Cube) (s : ℤ) :
    eval u z t (H s p) = (R:ℝ)*E*(UOut + s*cz z*(1-outerV (1-2*t) (T p u z t) (-T (dt p) u z t/2))) := by
  rw [H,plus_e,scale_e,scale_e,unit_e,ey,sub_e,scale_e,unit_e,V_e]
  norm_num [U,R,UOut,cz];ring

lemma sc_val (u : ℝ) : e u sc = R*(sz u-wz u) := by
  rw [sz,wz]
  have q : sc = minus sn sd := by decide
  rw [q,e_minus];field_simp [show (R:ℝ)≠0 by norm_num [R]]
lemma cv_val (u : ℝ) : e u cv = R*(zz u+cz u-1) := by
  rw [zz,cz]
  have q : cv = minus (plus ss cs) [R] := by decide
  rw [q,e_minus,e_plus,e_c];field_simp [show (R:ℝ)≠0 by norm_num [R]]
lemma sn_val (u : ℝ) : e u sn = R*sz u := by
  rw [sz];field_simp [show (R:ℝ)≠0 by norm_num [R]]
lemma cs_val (u : ℝ) : e u cs = R*cz u := by
  rw [cz];field_simp [show (R:ℝ)≠0 by norm_num [R]]
lemma sd_val (u : ℝ) : e u sd = R*wz u := by
  rw [wz];field_simp [show (R:ℝ)≠0 by norm_num [R]]
lemma ss_val (u : ℝ) : e u ss = R*zz u := by
  rw [zz];field_simp [show (R:ℝ)≠0 by norm_num [R]]
lemma du_val (p : Cube) : eval u z t (du p) = E*T (du p) u z t := by
  rw [T];field_simp [show (E:ℝ)≠0 by norm_num [E]]
lemma dz_val (p : Cube) : eval u z t (dz p) = E*T (dz p) u z t := by
  rw [T];field_simp [show (E:ℝ)≠0 by norm_num [E]]
lemma inv_eq : (invR:ℝ) = R*alpha := by
  rw [alpha];field_simp [show (R:ℝ)≠0 by norm_num [R]]
lemma oy_eq (t : ℝ) : e t oy2 = 4*t*(1-t) := by norm_num [oy2,e,ev,ofZ];ring

set_option maxHeartbeats 2000000 in
lemma main_e (s : ℤ) : eval u z t (main s (P s)) = denom * nom s u z t := by
  simp only [main,td,plus_e,scale_e,ex,ey,ez,H_e,V_e,N_e,unit_e,du_val,dz_val]
  rw [sc_val,sn_val,sn_val,cs_val,sd_val,ss_val,cv_val,oy_eq,inv_eq]
  have v : e t [0,0,4] = 4*t^2 := by norm_num [e,ev,ofZ];ring
  rw [v,e_u]
  unfold nom approx form denom
  push_cast
  rw [inv_eq]
  ring
#print axioms main_e
end
end DT.Safe23
