/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDynamicMass
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStability

/-! # SI second variation on the full physical displacement space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

open Bath.Burn.Rel.Mild.Pulse.Spatial Stress
namespace Dilated

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    {u : WallData v H pulsePermeability p q b i o U V D W Ψ C}
    {ρ σ γ : ℝ} {s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1}
    (e : Evolution u s) {L ε : ℝ} (pl : 0 < L)

/-- The factor on the potential energy is the volume dilation. The velocity
is already in the physical L² space and receives no further factor. -/
def potential (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1) (L : ℝ) (x : s.V) :=
  L^3 * (‖x‖^2 - ‖s.j x‖^2)

def total (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1) (L : ℝ)
    (z : s.V × Velocity v L) := ‖z.2‖^2 + potential s L z.1

def Bcore (ε : ℝ) : s.V →L[ℝ] ShellL2 (Dilation.back L ⁻¹' Core v) :=
  magneticUnit ε • (field pl v.dom.oi.measurableSet).toContinuousLinearMap.comp e.strain.B₁

def Bmiddle (ε : ℝ) : s.V →L[ℝ] ShellL2 (Dilation.back L ⁻¹' Middle v) :=
  magneticUnit ε • (field pl (v.dom.oo.measurableSet.diff v.dom.oi.measurableSet)
    ).toContinuousLinearMap.comp e.strain.B₂

def Bwall (ε : ℝ) : s.V →L[ℝ] ShellL2 (Dilation.back L ⁻¹' Exterior v W) :=
  magneticUnit ε • (field pl (u.wall.op.measurableSet.diff v.dom.oo.measurableSet)
    ).toContinuousLinearMap.comp e.strain.B₃

def divCore : s.V →L[ℝ] L2box (Dilation.back L ⁻¹' Core v) ℝ :=
  (field pl v.dom.oi.measurableSet).toContinuousLinearMap.comp e.strain.d₁

def divMiddle : s.V →L[ℝ] L2box (Dilation.back L ⁻¹' Middle v) ℝ :=
  (field pl (v.dom.oo.measurableSet.diff v.dom.oi.measurableSet)
    ).toContinuousLinearMap.comp e.strain.d₂

def innerHeight (L : ℝ) : s.V →L[ℝ] Heights := L • e.normal.h

def outerHeight (L : ℝ) : s.V →L[ℝ] Heights := L • e.normal.g

/-- Physical meanings of all extended observables on compatible classical motions.
Heights use the reference Fourier coordinates with physical displacement units. -/
structure Represents (ε : ℝ) (x : s.V) (f g : Label) (P Q : Space → Space) : Prop where
  core : ⇑(place s.j (velocity pl v) L x).fst =ᵐ[volume.restrict (Dilation.back L ⁻¹' Core v)]
    √ρ • P
  middle : ⇑(place s.j (velocity pl v) L x).snd =ᵐ[volume.restrict (Dilation.back L ⁻¹' Middle v)]
    √σ • Q
  magnetic₁ : ⇑(Bcore e pl ε x) =ᵐ[volume.restrict (Dilation.back L ⁻¹' Core v)]
    frozen P (magneticUnit ε • (v.F ∘ Dilation.back L))
  magnetic₂ : ⇑(Bmiddle e pl ε x) =ᵐ[volume.restrict (Dilation.back L ⁻¹' Middle v)]
    frozen Q (magneticUnit ε • (v.G ∘ Dilation.back L))
  compression₁ : ⇑(divCore e pl x) =ᵐ[volume.restrict (Dilation.back L ⁻¹' Core v)] fieldDiv P
  compression₂ : ⇑(divMiddle e pl x) =ᵐ[volume.restrict (Dilation.back L ⁻¹' Middle v)] fieldDiv Q
  h₁ : ∀ k, (innerHeight e L x) k = coefficients i f k
  h₂ : ∀ k, (outerHeight e L x) k = coefficients o g k
  least : Amplitude.response v H W L ε g (Bwall e pl ε x)
  energy : potential s L x = Amplitude.quadratic v H i o Ψ W L ε f g P Q (Bwall e pl ε x) γ p q

private theorem mass_ae {D : Set Space} (md : MeasurableSet D) (r : ℝ)
    {a : ShellL2 D} {P : Space → Space} (h : ⇑a =ᵐ[volume.restrict D] P) :
    ⇑(L • field pl md (r • a) : ShellL2 _) =ᵐ[volume.restrict (Dilation.back L ⁻¹' D)]
      r • Dilation.stretch L P := by
  rw [map_smul,smul_comm L]
  filter_upwards [Lp.coeFn_smul r (L • field pl md a),Lp.coeFn_smul L (field pl md a),
    field_ae pl md a h] with x hx hy hz
  rw [hx,Pi.smul_apply,hy,Pi.smul_apply,hz]
  rfl

private theorem frozen_ae {D : Set Space} (md : MeasurableSet D) (r : ℝ)
    {a : ShellL2 D} {P M : Space → Space} (h : ⇑a =ᵐ[volume.restrict D] frozen P M) :
    ⇑(r • field pl md a : ShellL2 _) =ᵐ[volume.restrict (Dilation.back L ⁻¹' D)]
      frozen (Dilation.stretch L P) (r • (M ∘ Dilation.back L)) := by
  rw [Amplitude.curl,Dilation.stretch_curl pl]
  filter_upwards [Lp.coeFn_smul r (field pl md a),field_ae pl md a h] with x hx hy
  rw [hx,Pi.smul_apply,hy,Pi.smul_apply]

theorem represents_stretch (he : 0 < ε) (a : Motion i o Ψ) :
    Represents e pl ε (s.i a) (L • first a) (L • last a)
      (Dilation.stretch L (X a)) (Dilation.stretch L (Y a)) := by
  have m := v.dom.oo.measurableSet.diff v.dom.oi.measurableSet
  have n := u.wall.op.measurableSet.diff v.dom.oo.measurableSet
  obtain ⟨T,lt,ht,et,_⟩ := Dilation.least_scale pl n (compact u) (least u a)
  have te : field pl n (responseMap u a) = T :=
    Lp.ext ((field_ae pl n (responseMap u a) EventuallyEq.rfl).trans ht.symm)
  have bw : Bwall e pl ε (s.i a) = magneticUnit ε • T := by
    change magneticUnit ε • field pl n (e.strain.B₃ (s.i a)) = _
    rw [e.strain.eq₃,te]
  constructor
  · rw [place_apply,s.lift]
    exact mass_ae pl v.dom.oi.measurableSet _ (mem v.dom.ci (valid a).cx.continuous).coeFn_toLp
  · rw [place_apply,s.lift]
    exact mass_ae pl m _ (mem (cp_middle v) (valid a).cy.continuous).coeFn_toLp
  · change ⇑(magneticUnit ε • field pl v.dom.oi.measurableSet
      (e.strain.B₁ (s.i a)) : ShellL2 _) =ᵐ[_] _
    rw [e.strain.eq₁]
    exact frozen_ae pl v.dom.oi.measurableSet _ (frozen_local_mem v.dom.ci v.coreVac.isOpen
      v.dom.first (valid a).cx v.coreVac.contDiffOn).coeFn_toLp
  · change ⇑(magneticUnit ε • field pl m (e.strain.B₂ (s.i a)) : ShellL2 _) =ᵐ[_] _
    rw [e.strain.eq₂]
    exact frozen_ae pl m _ (frozen_local_mem (cp_middle v) v.shellVac.isOpen
      ((inc_middle v).trans v.dom.middle) (valid a).cy v.shellVac.contDiffOn).coeFn_toLp
  · change ⇑(field pl v.dom.oi.measurableSet (e.strain.d₁ (s.i a))) =ᵐ[_] _
    rw [e.strain.eq₄,show fieldDiv (Dilation.stretch L (X a)) =
      fieldDiv (X a) ∘ Dilation.back L from funext (Dilation.stretch_div pl _)]
    exact field_ae pl v.dom.oi.measurableSet _
      (mem v.dom.ci (continuous_fieldDiv (valid a).cx)).coeFn_toLp
  · change ⇑(field pl m (e.strain.d₂ (s.i a))) =ᵐ[_] _
    rw [e.strain.eq₅,show fieldDiv (Dilation.stretch L (Y a)) =
      fieldDiv (Y a) ∘ Dilation.back L from funext (Dilation.stretch_div pl _)]
    exact field_ae pl m _
      (mem (cp_middle v) (continuous_fieldDiv (valid a).cy)).coeFn_toLp
  · intro k
    change (L • e.normal.h (s.i a) : Heights) k = _
    rw [e.normal.first_eq,← map_smul]
    rfl
  · intro k
    change (L • e.normal.g (s.i a) : Heights) k = _
    rw [e.normal.last_eq,← map_smul]
    rfl
  · rw [bw]
    exact Amplitude.least lt (magnetic_positive he)
  rw [bw,Amplitude.quadratic_eq he,Dilation.quadratic_scale v pl et,potential,
    s.norm_sq,s.lift,one_mul,add_sub_cancel_right,action_eq]
  rfl

/-- Surjectivity on smooth motions is exact at all positive scales. -/
theorem represents (he : 0 < ε) {f g : Label} {P Q : Space → Space}
    (h : Dilation.ScaledMotion L i o Ψ f g P Q) :
    ∃ a : Motion i o Ψ, Represents e pl ε (s.i a) f g P Q := by
  let a : Motion i o Ψ :=
    ⟨(L⁻¹ • f,L⁻¹ • g,Dilation.stretch L⁻¹ P,Dilation.stretch L⁻¹ Q),Dilation.unscale_motion h⟩
  refine ⟨a,?_⟩
  have k := represents_stretch e pl he a
  change Represents e pl ε (s.i a) (L • L⁻¹ • f) (L • L⁻¹ • g)
    (Dilation.stretch L (Dilation.stretch L⁻¹ P))
    (Dilation.stretch L (Dilation.stretch L⁻¹ Q)) at k
  rwa [Dilation.stretch_inverse pl,Dilation.stretch_inverse pl,
    smul_inv_smul₀ pl.ne',smul_inv_smul₀ pl.ne'] at k

end Dilated
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
