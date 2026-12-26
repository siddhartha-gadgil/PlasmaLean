/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingEstimatedEquilibrium

/-! # A dipole correction obtained by differentiation at a fixed face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum
open scoped RealInnerProductSpace


variable {o : CurvedFace} {μ : ℝ} {y u v : Space}

def Correction.of_normal (off : y ∉ range o.toTestFace.map)
    (b : HarmonicSide (core o.R o.z)ᶜ) (mb : MemLp b.Y 2 (volume.restrict (core o.R o.z)ᶜ))
    (tan : ∀ q, ⟪(dipole μ y u v + b.Y) (o.toTestFace.map q),o.N q⟫ = 0) :
    Correction o μ y u v := by
  refine ⟨off,b,mb,?_⟩
  funext q
  have h := tan q
  simp only [Pi.add_apply,inner_add_left] at h
  simp only [flux,Pi.neg_apply]
  linear_combination o.area q * h

def Correction.of_tangent (off : y ∉ range o.toTestFace.map)
    (b : HarmonicSide (core o.R o.z)ᶜ) (mb : MemLp b.Y 2 (volume.restrict (core o.R o.z)ᶜ))
    (tan : TangentTrace o.R o.z (dipole μ y u v + b.Y)) :
    Correction o μ y u v := by
  refine Correction.of_normal off b mb ?_
  intro q
  obtain ⟨s,hs⟩ := tan q
  exact hs ▸ o.normal q s

/-- The boundary point and its normal are fixed during a control variation. -/
theorem deriv_normal_zero {B : ℝ → Space → Space} {D : Space → Space} {s : ℝ}
    (tan : ∀ᶠ t in 𝓝 s, ∀ q, ⟪B t (o.toTestFace.map q),o.N q⟫ = 0)
    (diff : ∀ q, HasDerivAt (fun t => B t (o.toTestFace.map q)) (D (o.toTestFace.map q)) s)
    (q : AnglePoint) : ⟪D (o.toTestFace.map q),o.N q⟫ = 0 := by
  have d := HasDerivAt.inner ℝ (diff q) (hasDerivAt_const s (o.N q))
  have c : HasDerivAt (fun t => ⟪B t (o.toTestFace.map q),o.N q⟫) 0 s :=
    (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq (tan.mono fun _ h => h q)
  simpa using d.unique c

theorem deriv_tangent (o : CurvedFace) {B : ℝ → Space → Space} {D : Space → Space} {s : ℝ}
    (tan : ∀ᶠ t in 𝓝 s, TangentTrace o.R o.z (B t))
    (diff : ∀ q, HasDerivAt (fun t => B t (o.toTestFace.map q)) (D (o.toTestFace.map q)) s) :
    TangentTrace o.R o.z D := by
  intro q
  apply SmoothBoundary.tangent_of_normal_zero o q
  apply deriv_normal_zero (B := B) _ diff
  filter_upwards [tan] with t ht
  intro p
  obtain ⟨w,hw⟩ := ht p
  exact hw ▸ o.normal p w

def Correction.of_variation (off : y ∉ range o.toTestFace.map)
    (b : HarmonicSide (core o.R o.z)ᶜ) (mb : MemLp b.Y 2 (volume.restrict (core o.R o.z)ᶜ))
    {B : ℝ → Space → Space} {s : ℝ}
    (tan : ∀ᶠ t in 𝓝 s, TangentTrace o.R o.z (B t))
    (diff : ∀ q, HasDerivAt (fun t => B t (o.toTestFace.map q))
      ((dipole μ y u v + b.Y) (o.toTestFace.map q)) s) :
    Correction o μ y u v :=
  Correction.of_tangent off b mb (deriv_tangent o tan diff)

/-- A single control direction in an arbitrary normed parameter space.
Only the derivatives at points of the face enter the boundary condition. -/
def Correction.of_direction {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (off : y ∉ range o.toTestFace.map)
    (b : HarmonicSide (core o.R o.z)ᶜ) (mb : MemLp b.Y 2 (volume.restrict (core o.R o.z)ᶜ))
    {B : X → Space → Space} {s : X} (d : X)
    (tan : ∀ᶠ t in 𝓝 s, TangentTrace o.R o.z (B t))
    (diff : ∀ q, DifferentiableAt ℝ (fun t => B t (o.toTestFace.map q)) s)
    (split : ∀ q, fderiv ℝ (fun t => B t (o.toTestFace.map q)) s d =
      (dipole μ y u v + b.Y) (o.toTestFace.map q)) :
    Correction o μ y u v := by
  let line := fun r : ℝ => s + r • d
  have zero : line 0 = s := by simp [line]
  have dl : HasDerivAt line d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add s
  refine Correction.of_variation (B := B ∘ line) (s := 0) off b mb ?_ ?_
  · have e : Tendsto line (𝓝 0) (𝓝 s) := zero ▸ dl.continuousAt.tendsto
    exact e.eventually tan
  intro q
  rw [← split]
  have f := (diff q).hasFDerivAt
  exact (show HasFDerivAt (fun t => B t (o.toTestFace.map q))
    (fderiv ℝ (fun t => B t (o.toTestFace.map q)) s) (line 0) from by
      rw [zero]; exact f).comp_hasDerivAt 0 dl

end PlasmaLean.Circular.CoilControl.SmoothBoundary
