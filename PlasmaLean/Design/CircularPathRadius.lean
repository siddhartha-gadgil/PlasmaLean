/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingWinding
public import PlasmaLean.Design.CircularCartesianTube
public import PlasmaLean.Design.CircularPathAngle

/-! # The component of a field torus containing the magnetic axis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Contract Forms Fields
variable {p : Poly}


variable {R z : ℝ → ℝ → ℝ} {ι : ℝ}

private theorem cyl_eq (x φ y : ℝ) : cylPoint x φ y = position φ (x-1) y := by
  simpa using cyl_position φ (x-1,y)

theorem radius_eq (h : IrrationalTorus p R z ι) (x φ : ℝ) :
    torusRadius R z (x,φ) = √((R x φ-1)^2+(z x φ)^2) := by
  change Metric.infDist (cylPoint _ _ _) _ = _
  rw [cyl_eq]
  exact axis_distance φ (R x φ-1,z x φ) (by simpa using (h.2.1 1 one_pos).R_pos x φ)

theorem path_radius (h : IrrationalTorus p R z ι)
    {γ : ℝ → Euclid3} (cg : Continuous γ) (start : γ 0 = circle 0)
    (dom : ∀ t, γ t ∈ domain) (off : ∀ t, γ t ∉ range (torusMap R z)) (t : ℝ) :
    ∃ q, Metric.infDist (γ t) mirrorAxis < torusRadius R z q := by
  obtain ⟨φ,u,cφ,cu,eq⟩ := path_angle cg dom
  have tor := h.2.1 1 one_pos
  obtain ⟨Θ,angle⟩ := h.2.2.2.2.2.2.1
  let f : ℝ × ℝ → ℂ := fun q => ⟨R q.1 (φ q.2)-1,z q.1 (φ q.2)⟩
  let w : ℝ → ℂ := fun t => ⟨(u t).1,(u t).2⟩
  have c : Continuous (fun q : ℝ × ℝ => (q.1,φ q.2)) := by fun_prop
  have cf : Continuous f := Complex.continuous_ofReal.comp
    ((tor.continuous_R.comp c).sub continuous_const) |>.add
      ((Complex.continuous_ofReal.comp (tor.continuous_z.comp c)).mul continuous_const) |>.congr
        (fun q => Complex.re_add_im (f q))
  have cw : Continuous w := Complex.continuous_ofReal.comp cu.fst |>.add
    ((Complex.continuous_ofReal.comp cu.snd).mul continuous_const) |>.congr
      (fun q => Complex.re_add_im (w q))
  have nw (s : ℝ) : ‖w s‖ = Metric.infDist (γ s) mirrorAxis := by
    rw [(eq s).2.2,Complex.norm_def,Complex.normSq_apply]
    simp [w,sq]
  have init : w 0 = 0 := norm_eq_zero.mp (by rw [nw,start,circle_zero_distance])
  have rep (x s : ℝ) : f (x+2*π,s) = f (x,s) := by
    simp [f,tor.per_θ_R,tor.per_θ_z]
  have avoid (x s : ℝ) : f (x,s) ≠ w s := by
    intro e
    have ex : R x (φ s)-1 = (u s).1 := congrArg Complex.re e
    have ey : z x (φ s) = (u s).2 := congrArg Complex.im e
    apply off s
    refine ⟨(x,φ s),?_⟩
    change cylPoint (R x (φ s)) (φ s) (z x (φ s)) = γ s
    rw [cyl_eq,ex,ey,(eq s).2.1]
  have polar (x : ℝ) : ∃ r : ℝ, 0 < r ∧
      f (x,0) = (r:ℂ)*Complex.exp (Θ x (φ 0)*Complex.I) := by
    obtain ⟨r,rp,a,b⟩ := angle.polar x (φ 0)
    rw [sub_zero] at b
    refine ⟨r,rp,?_⟩
    rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    apply Complex.ext <;> simp [f,-Complex.ofReal_cos,-Complex.ofReal_sin,a,b]
  obtain ⟨x,lt⟩ := moving_winding (θ := fun x => Θ x (φ 0)) cf cw init rep avoid
    (angle.continuous.comp (continuous_id.prodMk continuous_const))
    (fun x => angle.wind_θ x _) polar t
  refine ⟨(x,φ t),?_⟩
  rw [← nw,h |> radius_eq]
  simpa [Complex.norm_def,Complex.normSq_apply,f,sq] using lt

end PlasmaLean.Circular.Construction.Flow.PhaseData
