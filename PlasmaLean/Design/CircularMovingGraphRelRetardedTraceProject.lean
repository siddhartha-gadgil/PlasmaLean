/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceTensor

/-! # Renormalizing mild L¹ solutions along characteristics -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace Spatial
open Average (V)
variable {φ ψ a : Base → ℝ} {b : Base → Grad} {x : Space} {T : ℝ}
  {w : Fin 6 → Space → ℝ} {m q : Fin 6 → ℝ} {D H : Flight.Field}
  {Y Z : ℝ → Total} {U G : Base → ℝ} {F : Base → Space}

def mass (w : Fin 6 → Space → ℝ) (z : Species.Momentum) := w z.1 z.2

def current (m : Fin 6 → ℝ) (w : Fin 6 → Space → ℝ) (y : Species.Momentum → ℝ)
    (z : Species.Momentum) := (y z * mass w z) • V (m z.1) z.2

def defect (m q : Fin 6 → ℝ) (D H : Flight.Field) (w : Fin 6 → Space → ℝ)
    (y g : Species.Momentum → ℝ) (t : ℝ) (a : Space) (z : Species.Momentum) :=
  g z * mass w z + y z * kick m q D H w t (a,z)

def slice (u : Total) (x : Space) (p : Species.Momentum) := u (x,p)

def density (w : Fin 6 → Space → ℝ) (y : Species.Momentum → ℝ) :=
  ∫ z, y z * mass w z ∂Species.μ

structure Project (m q : Fin 6 → ℝ) (D H : Flight.Field) (w : Fin 6 → Space → ℝ)
    (Y Z : ℝ → Total) (U : Base → ℝ) (F : Base → Space) (G : Base → ℝ)
    (t : ℝ) (a : Space) : Prop where
  mass_int : Integrable (fun z => slice (Y t) a z * mass w z) Species.μ
  flux_int : Integrable (current m w (slice (Y t) a)) Species.μ
  cost_int : Integrable (defect m q D H w (slice (Y t) a) (slice (Z t) a) t a) Species.μ
  value : U (a,t) = density w (slice (Y t) a)
  flux : F (a,t) = ∫ z, current m w (slice (Y t) a) z ∂Species.μ
  cost : G (a,t) = ∫ z, defect m q D H w (slice (Y t) a) (slice (Z t) a) t a z ∂Species.μ

theorem Project.pair {t : ℝ} (g : Project m q D H w Y Z U F G t x)
    (r : Partials φ a b) (e : ∀ y s, s ∈ Icc 0 T → ψ (y,s) = φ (y,s))
    (j : ∀ i, ContDiff ℝ 1 (w i)) (ht : t ∈ Ioo 0 T) :
    (∫ z, Z t (x,z) * eval (tensor ψ w) t (x,z) +
      Y t (x,z) * eval (stream m q D H (tensor ψ w)) t (x,z) ∂Species.μ) =
      G (x,t)*φ (x,t) + (U (x,t)*a (x,t) + b (x,t) (F (x,t))) := by
  erw [g.cost,g.value,g.flux,density,← integral_mul_const,← integral_mul_const,
    ← (b (x,t)).integral_comp_comm g.flux_int,
    ← integral_add (g.mass_int.mul_const (a (x,t))) ((b (x,t)).integrable_comp g.flux_int),
    ← integral_add (g.cost_int.mul_const _)
      ((g.mass_int.mul_const (a (x,t))).add ((b (x,t)).integrable_comp g.flux_int))]
  apply integral_congr_ae
  filter_upwards with z
  rw [stream_tensor m q D H r e j ht]
  simp only [eval,tensor,e x t ⟨ht.1.le,ht.2.le⟩,defect,mass,slice,current,map_smul,
    smul_eq_mul,Pi.add_apply]
  ring

theorem Partials.off (r : Partials φ a b)
    (z : ∀ y s, s ∈ Icc 0 T → T ≤ ‖y-x‖ → φ (y,s) = 0)
    {y : Space} {t : ℝ} (ht : t ∈ Ioo 0 T) (l : y ∉ closedBall x T) :
    φ (y,t) = 0 ∧ a (y,t) = 0 ∧ b (y,t) = 0 := by
  have u : T < ‖y-x‖ := lt_of_not_ge (mt mem_closedBall_iff_norm.mpr l)
  have g : (fun s => φ (y,s)) =ᶠ[𝓝 t] (fun _ => 0) :=
    Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs => z y s hs u.le
  have h : (fun v => φ (v,t)) =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds l] with v hv
    exact z v t ⟨ht.1.le,ht.2.le⟩ (lt_of_not_ge (mt mem_closedBall_iff_norm.mpr hv)).le
  exact ⟨g.eq_of_nhds,(r.deriv y t).1.unique ((hasDerivAt_const t 0).congr_of_eventuallyEq g),
    (r.deriv y t).2.unique ((hasFDerivAt_const (𝕜:=ℝ) 0 y).congr_of_eventuallyEq h)⟩

end Spatial

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
