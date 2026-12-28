/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCrossMeasured

/-! # One-way light crossing and exact export at every pulse time -/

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
open scoped ContDiff ENNReal


namespace Device


variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

open Conduction

open Grey Bath
variable {ρ M t χ : ℝ} {G : Space → ℝ}



variable {D : Set Space} {A : ℝ}

/-- Each one-way reading is nonnegative and small after division by
volume. The cases lit = false and lit = true are the empty launch and
the funded launch, respectively. -/
theorem Record.two_sided (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (pχ : 0 < χ)
    (w : ControlVolume ρ D A) (big : 1 ≤ SI.light*Λ)
    (ht : t ∈ Icc (0:ℝ) 10) (lit : Bool) :
    let T := Dilation.back (SI.light*Λ) ⁻¹' D
    let q := if lit then Grey.source x.control χ 0 else 0
    let m := medium x.control pχ env.continuous
    let f := directed r.system x χ t T lit
    f true - f false = m.outward T q 0 t ∧
    ∀ out, f out / volume.real T ∈ Icc 0 (2*A*(32*χ+52*χ^2)*t/(volume.real D*Λ)) ∧
      Tendsto (fun h => ∫ n, m.sideRate T q t out h n ∂isotropic)
        (𝓝[>] 0) (𝓝 (f out)) := by
  intro T q m f
  have pρ := env.cone.outer.radius
  obtain ⟨_,_,reg,_⟩ := w.located pρ big
  have g := regime x.control pχ env.continuous env.lower
  have pq : q ∈ Icc (0:ℝ) (Grey.source x.control χ 0) := by
    have b := (g.range 0 (by norm_num)).1.le
    unfold q
    split <;> simp [b]
  have h : f = m.grossFlux T q t := funext (rec.directed_eq env pχ w big ht lit)
  obtain ⟨C,pc,k⟩ := reg.layer
  rw [h]
  refine ⟨g.gross_difference reg pc k pq ht,fun out => ?_⟩
  exact ⟨g.gross_per_volume w.regular (w.reference pρ) w.positive w.layer big pq ht out,
    g.gross_limit reg pc k pq ht out⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
