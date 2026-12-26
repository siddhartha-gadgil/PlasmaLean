/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPhysicalEquilibrium
public import PlasmaLean.Design.CircularMovingSurfaceResponse
public import PlasmaLean.Design.CircularMovingMeridionalGraph

/-! # Meridional graphs and tangency along a shape path -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

variable (i : CurvedFace)

open CoilControl
open scoped RealInnerProductSpace

open PhaseData

variable {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ}
  {V : Submodule ℝ (Jet K n)}

open Frequency SmoothBoundary

open TraceProduct

/-- A displacement measured by its inward normal component, at fixed azimuth. -/
def velocity (g : Label) : Map3 := fun q => g q • i.meridional q

/-- Meridional graph in the original surface chart. -/
def chart (g : Label) : Map3 := i.toTestFace.map + i.velocity g

theorem chart_eq (pos : ∀ a u, 0 < i.R a u) (g : Label) :
    i.chart g = Forms.torusMap
      (fun a u => i.R a u + g (a,u) * i.meridionalR (a,u))
      (fun a u => i.z a u + g (a,u) * i.meridionalZ (a,u)) := by
  funext q
  change Forms.torusMap i.R i.z q + g q • i.meridional q = _
  rw [i.meridional_eq pos]
  ext k
  fin_cases k <;> simp [Forms.torusMap,cylPoint] <;> ring

theorem velocity_normal (g : Label) (q : Plane) : ⟪i.velocity g q,i.N q⟫ = g q := by
  rw [velocity,real_inner_smul_left,i.meridional_normal,mul_one]

theorem cell_motion {s : ℕ} (hs : 4 ≤ s) (x : ScalarModes) (t : ℝ) :
    i.chart (synthesis s (t • x)) =
      i.toTestFace.map + t • i.velocity (synthesis s x) := by
  funext q
  simp only [chart,velocity,Pi.add_apply,Pi.smul_apply,← evaluate_apply hs q,
    map_smul,smul_eq_mul,mul_smul]

/-- Tangency after applying a common nonzero field scale. -/
theorem unscale_tangent {l : ℝ} (pl : 0 < l) {D : Plane →L[ℝ] Space} {B : Space}
    (h : ∃ v, D v = l • B) : ∃ v, D v = B := by
  obtain ⟨v,hv⟩ := h
  exact ⟨l⁻¹ • v,by rw [map_smul,hv,inv_smul_smul₀ pl.ne']⟩

/-- A stack realizing the traces on the two specified graphs. -/
def OnGraphs (o : CurvedFace) (l : ℝ) (j : Jet K n) (f g : Label) (a b d e : Map3) :=
  ∃ v : TraceVacuum l j a b d e, Forms.torusMap v.R v.z = i.chart f ∧
    Forms.torusMap v.S v.w = o.chart g

/-- A trace is tangent along a ray of surface displacements. -/
def Follows (g : Label) (a : ℝ → Map3) :=
  ∀ q, ∀ᶠ t in 𝓝 (0:ℝ), ∃ v, fderiv ℝ (i.toTestFace.map + t • i.velocity g) q v = a t q

omit [CompactSpace ↥K] in
theorem graph_tangent (o : CurvedFace) {s : ℕ} (hs : 4 ≤ s)
    {l : ℝ} (pl : 0 < l) (j : Jet K n) (x : SurfacePair) (a b d e : ℝ → Map3)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), i.OnGraphs o l j (synthesis s (t • x.1))
      (synthesis s (t • x.2)) (a t) (b t) (d t) (e t)) :
    i.Follows (synthesis s x.1) a ∧ i.Follows (synthesis s x.1) b ∧
    o.Follows (synthesis s x.2) d ∧ o.Follows (synthesis s x.2) e := by
  have r (q) : ∀ᶠ t in 𝓝 (0 : ℝ),
      (∃ v, fderiv ℝ (i.toTestFace.map + t • i.velocity (synthesis s x.1)) q v = a t q) ∧
      (∃ v, fderiv ℝ (i.toTestFace.map + t • i.velocity (synthesis s x.1)) q v = b t q) ∧
      (∃ v, fderiv ℝ (o.toTestFace.map + t • o.velocity (synthesis s x.2)) q v = d t q) ∧
      (∃ v, fderiv ℝ (o.toTestFace.map + t • o.velocity (synthesis s x.2)) q v = e t q) := by
    filter_upwards [h] with t ht
    obtain ⟨v,h₁,h₂⟩ := ht
    rw [i.cell_motion hs] at h₁
    rw [o.cell_motion hs] at h₂
    rw [← h₁,← h₂]
    exact ⟨unscale_tangent pl (v.tangent₁ q),unscale_tangent pl (v.tangent₂ q),
      unscale_tangent pl (v.tangent₃ q),unscale_tangent pl (v.tangent₄ q)⟩
  exact ⟨fun q => (r q).mono fun _ h => h.1,fun q => (r q).mono fun _ h => h.2.1,
    fun q => (r q).mono fun _ h => h.2.2.1,fun q => (r q).mono fun _ h => h.2.2.2⟩

/-- Derivative at fixed label, split into the Eulerian and displacement terms. -/
def MaterialDerivative (g : Label) (B X : Space → Space) (a : ℝ → Map3) :=
  ∀ q, HasDerivAt (fun t => a t q)
    (X (i.toTestFace.map q) + fderiv ℝ B (i.toTestFace.map q) (i.velocity g q)) 0

theorem graph_response (pos : ∀ a u, 0 < i.R a u) {g : Label} (cg : ContDiff ℝ 1 g)
    {a b : ℝ → Map3} {X Y : Space → Space}
    (ref : ∀ q, a 0 q = i.X (i.toTestFace.map q) ∧ b 0 q = i.Y (i.toTestFace.map q))
    (ta : i.Follows g a) (tb : i.Follows g b)
    (da : i.MaterialDerivative g i.X X a) (db : i.MaterialDerivative g i.Y Y b) :
    SurfaceResponse i g X Y a b :=
  ⟨i.velocity g,cg.smul (i.meridional_smooth pos),i.velocity_normal g,
    ⟨fun q => (ref q).1,da,ta⟩,⟨fun q => (ref q).2,db,tb⟩⟩

/-- Harmonic corrections before imposing any boundary conditions. -/
structure Corrections (o : CurvedFace) where
  innerSide : HarmonicSide (closure (core i.R i.z))
  shell : HarmonicSide (closure (core o.R o.z) \ core i.R i.z)
  outside : HarmonicSide (core o.R o.z)ᶜ
  finite : MemLp outside.Y 2 (volume.restrict (core o.R o.z)ᶜ)

theorem chart_zero {s : ℕ} (hs : 4 ≤ s) :
    i.chart (synthesis s 0) = i.toTestFace.map := by
  have z : synthesis s 0 = 0 := map_zero (values hs)
  rw [z]
  funext q
  simp [chart,velocity]

omit [CompactSpace ↥K] in
theorem OnGraphs.outer_normal {o : CurvedFace} {l : ℝ} {j : Jet K n} {f : Label}
    {s : ℕ} {a b d e : Map3}
    (v : i.OnGraphs o l j f (synthesis s 0) a b d e) (hs : 4 ≤ s) (pl : 0 < l)
    (q : Plane) : ⟪e q,o.N q⟫ = 0 := by
  obtain ⟨w,_,eq⟩ := v
  rw [o.chart_zero hs] at eq
  have t := w.tangent₄ q
  rw [eq] at t
  obtain ⟨b,hb⟩ := unscale_tangent pl t
  rw [← hb]
  exact o.normal _ _

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
