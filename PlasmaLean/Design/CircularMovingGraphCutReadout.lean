/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutThermal

/-! # Thermal pulse transfer with all observation sets fixed before the data -/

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
namespace Cuts

open Burn.Operating Bath.Burn Bath.Burn.Retain
variable {A O W B E : Set Space} {c C M L : ℝ} {U : ℝ → Set Space}

open Metric
variable {T : ℝ} {hT : T ∈ Icc 15 15.01} {x : Retain.Layer T hT 0.01}
  {y : Retain.Layer T hT 0.009} {bad : Set Space} {h : PulseHistory 10}
  {s : Signals} {f : Thermal} {V N D J R : ℝ} {k : Finset (Fin 3 → ℤ)}

/-- Uncut input fields, densities and their weak laws throughout the
vessel. These assumptions are the ones still to be supplied by a spatial
kinetic solution. No balance or tolerance for a measured history occurs. -/
structure SpatialData (x : Retain.Layer T hT 0.01) (y : Retain.Layer T hT 0.009)
    (A O W E bad : Set Space) (R M : ℝ) (s : Signals) (f : Thermal) : Prop where
  laws : ∃ J, Laws A O E W J s
  timed : Spacetime E s.fusion ∧ Spacetime E s.alpha ∧ Spacetime E s.radiation ∧
    Spacetime E s.sink ∧ Spacetime E s.work
  reach : ∀ i, ∀ t ∈ Retain.I, ∀ᵐ z ∂volume, z ∉ cthickening R O → s.current i t z = 0
  profiles : ProfileData x y M A O E bad f.profile
  readings : ∃ D V N, D+12*N*V^2 ≤ M ∧ ThermalLaws A O W E R V N s f ∧
    LocalData x y D A O E bad s (f.extra s)

def Readout (n : Nested A O E B U) (k : Finset (Fin 3 → ℤ))
    (W bad : Set Space) (R M L : ℝ) : Prop :=
  ∀ {T : ℝ} {hT : T ∈ Icc 15 15.01} {x : Retain.Layer T hT 0.01}
    {y : Retain.Layer T hT 0.009} {s f},
  SpatialData x y A O W E bad R M s f → ∀ electric : ℝ → ℝ → ℝ,
    ∀ {p : Plant}, p.Safe → ∃ h, Passed n s f k L electric h

theorem readout (pr : 0 ≤ R) (n : Observes A O W B c C L E U)
    (tube : Tube A O B (R+2) M L bad) (g : Grid E (Dilation.back L ⁻¹' W) k)
    (cp : IsCompact (cthickening R (Dilation.back L ⁻¹' O)))
    (inside : cthickening R (Dilation.back L ⁻¹' O) ⊆ E)
    (tr : Transfers n.cuts bad M L) :
    Readout n.cuts k (Dilation.back L ⁻¹' W) bad R M L := by
  intro T hT x y s f data electric p safe
  obtain ⟨J,laws⟩ := data.laws
  obtain ⟨a,b,e,o,w⟩ := data.timed
  obtain ⟨D,V,N,inc,th,localData⟩ := data.readings
  have co := g.controlled tube pr le_rfl th.pv th.pn th.dispersion th.moments th.count_bound th.quiet
  have sub : E ⊆ Dilation.back L ⁻¹' W := subset_closure.trans n.wall
  have time := Timed.of_spacetime n.cuts a b e o w
  obtain ⟨h,d,el,prof,led,pass⟩ := measured_performance n.cuts tr sub laws time cp inside
    data.reach tube.measurable co inc data.profiles localData electric safe
  exact ⟨h,d,el,prof,led,fun _ hr _ ht =>
    centered_energy n.cuts sub g laws th co.toValid d hr ht,pass⟩

/-- The winding, wall and protected region are fixed before the scale.
All observation sets are chosen before the solution and its readouts. -/
def Tested (A O W : Set Space) (R : ℝ) : Prop :=
  ∃ B, Regular B ∧ closure B ⊆ A ∧ ∃ c C M₀ : ℝ, 0 < c ∧ c < C ∧ 20 ≤ M₀ ∧
    ∀ M : ℝ, M₀ ≤ M → ∀ᶠ L : ℝ in atTop, ∃ E U bad k,
      ∃ n : Observes A O W B c C L E U, Tube A O B (R+2) M L bad ∧
      Grid E (Dilation.back L ⁻¹' W) k ∧ cthickening R (Dilation.back L ⁻¹' O) ⊆ E ∧
      Readout n.cuts k (Dilation.back L ⁻¹' W) bad R M L

theorem tested (a : Regular A) (o : Regular O) (pa : 0 < volume.real A)
    (ma : volume.real A < volume.real O) (w : IsOpen W) (sub : closure O ⊆ W)
    (pr : 0 ≤ R) (given : PerformanceFamily A O W (R+2)) : Tested A O W R := by
  obtain ⟨S,b,ba,c,C,Z,pc,cc,pz,u⟩ := given
  refine ⟨S,b,ba,c,C,Z,pc,cc,pz,?_⟩
  intro M pm
  filter_upwards [u M pm,grid_clearance (B := S) (C := C) a o pa ma w sub pc R pr]
    with L ok space
  obtain ⟨E,U,bad,n,tube,tr⟩ := ok
  obtain ⟨⟨k,g⟩,cp,z⟩ := space E U n
  exact ⟨E,U,bad,k,n,tube,g,z,readout pr n tube g cp z tr⟩

theorem wall_tested {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {K W U V D : Set Space} {l μ p q C b : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space} {v : TraceVacuum l j A B G F}
    (data : WallData v H μ p q b i o U V D W Ψ C) {R : ℝ} (pr : 0 ≤ R) :
    Tested (core v.R v.z) (core v.S v.w) W R := by
  obtain ⟨g,h⟩ := matching_geometry v.dom.oi v.dom.oo v.dom.co v.nested
    ⟨_,data.pressure.2.1⟩ (fun e => v.dom.co.ne_univ (by rw [e,closure_univ]))
  have p := g.pos
  have a := g.inner
  have b := g.outer
  rw [h.total] at p
  rw [h.fraction] at a b
  exact tested (regular_core v.dom.inner v.dom.ci) (regular_core v.dom.outer v.dom.co)
    (by simpa using (lt_div_iff₀ p).mp a) ((div_lt_one p).mp b) data.wall.op data.gap pr
    (wall_performance data (by linarith))

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
