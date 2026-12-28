/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelUnifiedMarked

/-! # Uniform choice of the measured field and marked plan -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace


namespace Device

variable {τ b c ε : ℝ} (d : Device τ b)


variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {N Q L : ℝ} {α : Fin 6 → ℝ}
    {criterion : ℝ → Set Space → (ℝ → Set Space) → Prop}

/-- Choose a uniform ceiling and a plan before the sensor, launch error,
external draw and measured realization. -/
theorem uniform_marked (he : 0 < ε) (survey : d.Survey x y criterion)
    (pos : ∀ i, 0 ≤ α i) (q : Q < L) (u : 0 ≤ P.A+10*N)
    (hc : P.c = c) (hq : P.q = 0.01) :
    ∃ C E₀ B₀ Z F : ℝ, 0 ≤ E₀ ∧ 0 ≤ B₀ ∧ 0 ≤ Z ∧ 0 ≤ F ∧
    ∀ᶠ Λ : ℝ in atTop, ∃ (B : Set Space) (lo hi : ℝ),
      ∃ p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ,
        criterion Λ p.E p.U ∧ ∀ {P₀ R tol D : ℝ} {s : Sensors},
          ∀ r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W D Λ tol,
          ∃ z : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol,
            z.run = r.run ∧ z.cells = r.cells ∧ d.Marked p E₀ B₀ Z F z := by
  obtain ⟨B,b,ba,lo,hi,pc,_,plans⟩ := survey
  obtain ⟨_,bd⟩ := d.cap
  have mh := d.field_continuous.measurable
  obtain ⟨g,h⟩ := matching_geometry d.v.dom.oi d.v.dom.oo d.v.dom.co d.v.nested
    ⟨_,d.wall.pressure.2.1⟩ (fun e => d.v.dom.co.ne_univ (by rw [e,closure_univ]))
  have a := g.pos
  have left := g.inner
  have right := g.outer
  rw [h.total] at a
  rw [h.fraction] at left right
  have deep := (tendsto_id.const_mul_atTop light_pos).eventually d.pair.eventually_clear
  let rate (i : Fin 6) (v : ℝ) := α i / v^3
  have meas (i) : Measurable (rate i) := by unfold rate; fun_prop
  have sg (D : ℝ) := (SheetRun.cube_rates pos (show rate = _ from rfl) D).2.2
  obtain ⟨C,caps⟩ := undisturbed_transfer bd d.wall mh q meas sg P N u he hc hq x y
  obtain ⟨E₀,B₀,Z,pe,pb,pz,bounds⟩ := MeteredRun.uniform d.wall bd mh q meas (sg L) P N ε b ba
  obtain ⟨F,pf,force⟩ := uniform_force d.wall he bd mh q meas (sg L) P N b ba
  have t := accurate_plans (x:=x) (y:=y) d.sharp
    (regular_core d.v.dom.inner d.v.dom.ci) (regular_core d.v.dom.outer d.v.dom.co) b ba
    d.v.dom.nested (by simpa using (lt_div_iff₀ a).mp left) ((div_lt_one a).mp right)
    d.wall.wall.op pc hi C
  refine ⟨C,E₀,B₀,Z,F,pe,pb,pz,pf,?_⟩
  filter_upwards [t,plans C,caps,d.wall.separated,deep,bounds,force,eventually_gt_atTop 0]
    with Λ acc geom rep sep cl bound w pl
  obtain ⟨p,gp⟩ := geom
  refine ⟨B,lo,hi,p,gp,?_⟩
  intro P₀ R tol D s r
  obtain ⟨z,stat,e,cells⟩ := rep r
  exact ⟨z,e,cells,d.marked pl he pos sep cl (acc p) stat (bound z) (w z)⟩

end Device


end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
