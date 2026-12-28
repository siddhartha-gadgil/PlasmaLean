/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOperationLocality
public import PlasmaLean.Design.CircularMovingGraphRelEveryGaussRun
public import PlasmaLean.Design.CircularMovingGraphRelSpatialMeasured

/-! # SI measurements of the same physical limit and Maxwell trajectory -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse Pulse.Spatial Cuts

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {P₀ R N Q L ε Λ : ℝ} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ} {s : Sensors} {u : ℝ → Space → Cell}

namespace CompleteRun

variable {duration : (0:ℝ) ≤ 10}
    (r : CompleteRun v H x y (chargeUnit ε) 10 duration P P₀ R N Q L s rate Λ tol)

/-- This particular choice of SI representatives preserves the full distributions,
the signed raw reaction and the given angular law. Its electric and total magnetic
fields represent the same Maxwell evolution for every time slice. -/
structure Certified (W : Set Space) (u : ℝ → Space → Cell)
    (σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)) : Prop where
  thermal : Spatial.Thermal σ a.p P u
  rate_eq : ∀ i, σ.ν i = rate i.castSucc.castSucc
  fields : ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ x ∂volume, Dilation.back (SI.light*Λ) x ∈ W →
    let Y := forced (r.run 0).u₀ (fun s => -r.J s) t (Spatial.back x)
    σ.E t x = electricUnit ε • readE Y ∧
    σ.B t x = magneticUnit ε • (readB Y + H (Dilation.back (SI.light*Λ) x))

theorem scale_back (Λ : ℝ) (x : Space) :
    Dilation.back Λ (Spatial.back x) = Dilation.back (SI.light*Λ) x := by
  rw [Dilation.back,Dilation.back,Spatial.back,smul_smul,mul_inv_rev]

theorem scale_preimage (Λ : ℝ) (D : Set Space) :
    Dilation.back SI.light ⁻¹' (Dilation.back Λ ⁻¹' D) =
      Dilation.back (SI.light*Λ) ⁻¹' D := by
  ext x
  change Dilation.back Λ (Spatial.back x) ∈ D ↔ _
  rw [scale_back]
  rfl

theorem certify {W : Set Space} {G D K₀ : ℝ}
    (p : Every.Traces a.p P masses (charges (chargeUnit ε)) rate 10 L (Λ*R+10) (P.A+10*N)
      r.g (r.run 0).w (r.run 0).u₀ (H ∘ Dilation.back Λ) r.J u)
    (o : Observed (Dilation.back (SI.light*Λ) ⁻¹' W) (r.run 0).u₀ (H ∘ Dilation.back Λ) r.J K₀)
    (ho : o.Every) (f : Profiles a.p P u (P.A+10*N) G D)
    (pd : 0 < D) (sd : Sample.Singular D rate) :
    r.Certified W u (system o f pd sd p) := by
  refine ⟨Spatial.thermal o f pd sd p,fun _ => rfl,?_⟩
  intro t ht
  have m : QuasiMeasurePreserving Spatial.back volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
  filter_upwards [m.ae (ho t ht)] with x h hx
  have a : Spatial.back x ∈ meterSet (Dilation.back (SI.light*Λ) ⁻¹' W) := by
    change Dilation.back _ (SI.light • SI.light⁻¹ • x) ∈ W
    rwa [smul_inv_smul₀ light_pos.ne']
  obtain ⟨e,b⟩ := h a
  dsimp only
  rw [system_E,system_B,e,b,Function.comp_apply,scale_back]
  exact ⟨rfl,rfl⟩

end CompleteRun

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
