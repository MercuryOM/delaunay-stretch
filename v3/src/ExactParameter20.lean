import Plan20
import Lean20I
import Lean20J
open Real Set Filter Topology DT DT.Lean13K DT.Lean16H DT.CoverageLedger
open scoped RealInnerProductSpace Classical
namespace DT.Layer20
noncomputable section
open DT.Lean13E DT.Path19 DT.Anchored19
open DT.Lean20M

open DT.Lean20I DT.Lean20J
set_option maxHeartbeats 800000
theorem sign_left (X : ℝ) : left_sign X := by
  apply left_sign_of_j26
  intro x a
  have t := dottie_X_tight40 a.hx a.eq
  have i := central_x0_ULo_tight40 a.hx a.eq a.ix a.init
  have j := hOf_GGR_BBR_tight40
  have d : ∀ g ∈ Icc (-X) GGR, HasDerivAt x (DT.odeR ULoR g (x g)) g :=
    fun g m => a.ode g ⟨m.1,m.2.trans (by norm_num [GGR,GGZ,SR,S])⟩
  have m := ulo_xH_xG_tight (X:=X) (H:=hOf GGR BBR) (x:=x)
    (by norm_num [Iv40.mem,XIv40,SR40,S40,ulo_XLoZ,ulo_XHiZ,S20] at t ⊢
        exact ⟨by linarith only [t.1],by linarith only [t.2]⟩)
    (by norm_num [Iv40.mem,x0LoIv40,SR40,S40,ulo_x0LoZ,ulo_x0HiZ,S20] at i ⊢
        exact ⟨by linarith only [i.1],by linarith only [i.2]⟩)
    (by norm_num [Iv40.mem,hIv40,SR40,S40,ulo_HLoZ,ulo_HHiZ,S20] at j ⊢
        exact ⟨by linarith only [j.1],by linarith only [j.2]⟩) d
  norm_num [Iv40.mem,xgLo26Iv40,xhLo26Iv40,SR40,S40,
    ulo_xGLoZ,ulo_xGHiZ,ulo_xHLoZ,ulo_xHHiZ,S20] at m ⊢
  exact ⟨⟨by linarith only [m.2.1],by linarith only [m.2.2]⟩,
         ⟨by linarith only [m.1.1],by linarith only [m.1.2]⟩⟩
theorem sign_right (X : ℝ) : right_sign X := by
  apply right_sign_of_j26
  intro x a
  have t := dottie_X_tight40 a.hx a.eq
  have i := central_x0_UHi_tight40 a.hx a.eq a.ix a.init
  have j := hOf_GGR_BBR_tight40
  have d : ∀ g ∈ Icc (-X) GGR, HasDerivAt x (DT.odeR UHiR g (x g)) g :=
    fun g m => a.ode g ⟨m.1,m.2.trans (by norm_num [GGR,GGZ,SR,S])⟩
  have m := uhi_xH_xG_tight (X:=X) (H:=hOf GGR BBR) (x:=x)
    (by norm_num [Iv40.mem,XIv40,SR40,S40,uhi_XLoZ,uhi_XHiZ,S20] at t ⊢
        exact ⟨by linarith only [t.1],by linarith only [t.2]⟩)
    (by norm_num [Iv40.mem,x0HiIv40,SR40,S40,uhi_x0LoZ,uhi_x0HiZ,S20] at i ⊢
        exact ⟨by linarith only [i.1],by linarith only [i.2]⟩)
    (by norm_num [Iv40.mem,hIv40,SR40,S40,uhi_HLoZ,uhi_HHiZ,S20] at j ⊢
        exact ⟨by linarith only [j.1],by linarith only [j.2]⟩) d
  norm_num [Iv40.mem,xgHi26Iv40,xhHi26Iv40,SR40,S40,
    uhi_xGLoZ,uhi_xGHiZ,uhi_xHLoZ,uhi_xHHiZ,S20] at m ⊢
  exact ⟨⟨by linarith only [m.2.1],by linarith only [m.2.2]⟩,
         ⟨by linarith only [m.1.1],by linarith only [m.1.2]⟩⟩

theorem ideal_exists :
    ∃ p : Plan, p.U ∈ Ioo (1.59349860184618149760:ℝ) 1.59349860184618149764 := by
  obtain ⟨X,h,e⟩ := DT.exists_dottie_X
  obtain ⟨U,G,B,s,r,a⟩ := ideal_from_signs h e (sign_left X) (sign_right X)
  refine ⟨⟨U,X,G,B,s,a⟩,?_⟩
  change U ∈ Ioo _ _
  norm_num [ULoR,UHiR,ULoZ,UHiZ,SR,S] at r ⊢
  exact r

theorem label_equality :
    ∃ p : Plan, p.U ∈ Ioo (1.59349860184618149760:ℝ) 1.59349860184618149764 ∧
      (∀ g b, (g,b) ∈ Q → 0 ≤ M p.U p.s.x g b ∧
        (M p.U p.s.x g b = 0 ↔ g=p.G ∧ b=p.B)) ∧
      0 < dist (mirrorX p.E) p.E ∧
      (p.L - (-p.L)) / dist (mirrorX p.E) p.E = p.U := by
  obtain ⟨p,m⟩ := ideal_exists
  exact ⟨p,m,fun _ _ r => p.ideal.sel.unique_min r.1 r.2,p.ideal.gap,p.ideal.ratio⟩
#print axioms sign_left
#print axioms sign_right
#print axioms ideal_exists
#print axioms label_equality
#check label_equality
end
end DT.Layer20
