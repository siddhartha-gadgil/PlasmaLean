/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPhysicalForm

/-! # Guiding-centre equation in Cartesian position and parallel speed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {g : Flow p π} {θ : ℝ} (D : PhaseData g θ)

open scoped RealInnerProductSpace
local notation "State" => Euclid3 × ℝ
local notation "Chart" => ℝ × ℝ × Plane

/-- Magnetic flux is independent of phase and energy in the full chart. -/
theorem magnetic_pullback (hh : IsHarmonic p) (hp : Seed.Fits p) (u : ℝ) :
    ∀ᶠ x in 𝓝 (u,2-cos θ,(0:Plane)), ∀ v w : Chart,
      triple (target p (D.state x).1) (fderiv ℝ D.state x v).1 (fderiv ℝ D.state x w).1 =
        labelFlux p x.2.2 * (v.2.2.1*w.2.2.2 - v.2.2.2*w.2.2.1) := by
  have t : Tendsto (fun x : Chart => x.2.2) (𝓝 (u,2-cos θ,0)) (𝓝 0) :=
    continuousAt_snd.snd
  have a := D.angle_smooth u 1
  filter_upwards [D.dstate hh hp u,t.eventually (line_regular g hh hp 1),
    t.eventually (line_flux g hh hp),a.continuousAt.eventually
      (isOpen_Ioo.mem_nhds (D.angle_inside u)),a.eventually (by simp)]
    with x dx dr flux inside ax v w
  let L := (ContinuousLinearMap.snd ℝ ℝ Plane).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Plane))
  have c := (ax.differentiableAt (by simp)).hasFDerivAt.prodMk (L.hasFDerivAt (x := x))
  have d := ((dr _ inside).differentiableAt (by simp)).hasFDerivAt.comp
    x (f := fun y : Chart => (D.angle y,y.2.2)) c
  have es : fderiv ℝ D.spatial x = _ := d.fderiv
  rw [dx,dx,es]
  exact flux _ inside (fderiv ℝ D.angle x v,v.2.2) (fderiv ℝ D.angle x w,w.2.2)

/-- Unscaled phase derivative tested against all physical variations. -/
theorem phase_equation (hh : IsHarmonic p) (hp : Seed.Fits p) (u : ℝ) :
    ∀ᶠ x in 𝓝 (u,2-cos θ,(0:Plane)), ∀ ε : ℝ, D.Shell ε x → ∀ w : State,
      let y := D.state x
      let v := fderiv ℝ D.state x (D.direction ε x)
      triple (target p y.1) v.1 w.1 +
        ε * (fderiv ℝ (momentum p) y v w - fderiv ℝ (momentum p) y w v) =
        -ε * D.clock ε x * fderiv ℝ (hamiltonian p) y w := by
  have cx : ContDiffAt ℝ 2 D.state (u,2-cos θ,0) := by simpa using D.state_smooth hh hp u 2
  filter_upwards [cx.eventually (by simp),D.state_valid hh hp u,D.state_onto hh hp u,
    D.magnetic_pullback hh hp u,D.extended_equation hh hp u,
    eventually_eventually_nhds.mpr (D.momentum_pullback hh hp u),
    eventually_eventually_nhds.mpr (D.energy_pullback u)]
    with x dx good onto mag ext mom energy ε sh w
  obtain ⟨r,rfl⟩ := onto w
  obtain ⟨dm,dh⟩ := physical_regular hh good.1 good.2
  have k := skew_pullback (L := momentum p) (P := D.parallel) dx
    (dm.differentiableAt two_ne_zero) mom (D.direction ε x) r
  have eq : hamiltonian p ∘ D.state =ᶠ[𝓝 x] fun x => x.2.1 := energy
  let L := (ContinuousLinearMap.fst ℝ ℝ Plane).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Plane))
  have de : fderiv ℝ (hamiltonian p) (D.state x) (fderiv ℝ D.state x r) = r.2.1 := by
    have d := ((dh.differentiableAt two_ne_zero).hasFDerivAt.comp x
      (dx.differentiableAt two_ne_zero).hasFDerivAt).congr_of_eventuallyEq eq.symm
    exact congrArg (fun A : Chart →L[ℝ] ℝ => A r) (d.unique L.hasFDerivAt)
  dsimp only
  rw [mag,← k,de]
  exact ext ε sh r

/-- Dividing by the clock, never by parallel velocity, gives the
Cartesian equation at ordinary phases and both turning points. -/
theorem guiding_equation (hh : IsHarmonic p) (hp : Seed.Fits p) (u : ℝ) :
    ∀ᶠ x in 𝓝 (u,2-cos θ,(0:Plane)), ∀ ε : ℝ, D.Shell ε x → 0 < D.clock ε x →
      Guiding p ε (D.state x)
        ((D.clock ε x)⁻¹ • fderiv ℝ D.state x (D.direction ε x)) := by
  filter_upwards [D.phase_equation hh hp u] with x eq ε sh pos w
  let v := fderiv ℝ D.state x (D.direction ε x)
  let y := D.state x
  have t (c : ℝ) : triple (target p y.1) (c • v.1) w.1 = c * triple (target p y.1) v.1 w.1 := by
    simp only [triple,PiLp.smul_apply,smul_eq_mul]
    ring
  have h := eq ε sh w
  dsimp only at h
  rw [Prod.smul_fst,t,map_smul,smul_apply,map_smul,smul_eq_mul,smul_eq_mul]
  rw [← mul_sub,mul_left_comm ε,← mul_add,h]
  field_simp

end PlasmaLean.Circular.Construction.Flow.PhaseData
