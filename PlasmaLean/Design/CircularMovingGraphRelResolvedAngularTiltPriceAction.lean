/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceGauge

/-! # One-sided control of the shell action before choosing an outer torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Sensor
open Real Forms Contract

namespace Collar
open Design.RationalStellarator Newton
open scoped Manifold

variable {R z S w : ℝ → ℝ → ℝ} {K : Plane → Space} {P : Plane → ℝ}
variable {Ω : Set Space} {G Y : Space → Space} {a b c r s κ ξ η : ℝ}

def Faster (G : Space → Space) (c : ℝ) (f : Space → ℝ) (s : ℝ) (y : Space) : Prop :=
  s * ⟪toroidal y,G y⟫ < ⟪adjusted G c y,G y⟫ - fderiv ℝ f y (G y)

variable {X : Plane → Space} {t x : ℝ}

theorem near_action (k : EmbeddedTorus R z) (p : ∀ a b, 0 < R a b)
    (vac : VacuumField Ω G) (sub : range (Forms.torusMap R z) ⊆ Ω)
    (tr : WindingTrace (Forms.torusMap R z) X t x r b) (pr : 0 < r)
    (val : ∀ q, G (Forms.torusMap R z q) = tr.X q)
    (l : s < b*x) :
    ∃ U : Set Space, IsOpen U ∧ range (Forms.torusMap R z) ⊆ U ∧
      ∃ f : Space → ℝ, ContDiff ℝ 1 f ∧ ∀ y ∈ U, Faster G tr.c f s y := by
  obtain ⟨f,d,m⟩ := shell_scalar k p tr val
  refine ⟨interior {y | Faster G tr.c f s y},isOpen_interior,?_,f,d,
    fun _ i => interior_subset i⟩
  intro y i
  have o : y ∈ Design.RationalStellarator.domain := by
    obtain ⟨q,rfl⟩ := i
    exact chart_domain p q
  have c := (vac.analyticOnNhd y (sub i)).continuousAt
  have a := (toroidal_vacuum.analyticOnNhd y o).continuousAt
  have j : ContinuousAt (fun z => s * ⟪toroidal z,G z⟫) y :=
    continuousAt_const.mul (a.inner c)
  have v : ContinuousAt (fun z => ⟪adjusted G tr.c z,G z⟫ - fderiv ℝ f z (G z)) y :=
    ((c.sub (continuousAt_const.smul a)).inner c).sub
      ((d.continuous_fderiv one_ne_zero).continuousAt.clm_apply c)
  apply mem_interior_iff_mem_nhds.mpr
  apply j.eventually_lt v
  exact (mul_lt_mul_of_pos_right l (pr.trans_le (m y i).2)).trans_eq (m y i).1.symm

/-- Critical point of the adjusted potential on a nearby shell
straightened for its own rotation number. No estimates on the
derivatives of the conjugacy are involved. -/
theorem action_lower (k : EmbeddedTorus R z) (p : ∀ a b, 0 < R a b)
    (u : MarkedSeed (Forms.torusMap R z) (G ∘ Forms.torusMap R z) ξ b)
    {f : Space → ℝ} (d : ContDiff ℝ 1 f)
    (h : ∀ q, Faster G c f s (Forms.torusMap R z q)) : s < b*ξ+(u.c-c) := by
  let K := Forms.torusMap R z
  let Q := fun q => u.F q - c * q.2 - f (K q)
  have cf : ContDiff ℝ 1 (f ∘ K) :=
    d.comp (k.contDiff_torusMap.of_le (by norm_num))
  have ck := k.periodicTorus
  have i : ∀ x y, Q (x+2*π,y) = Q (x,y)+2*π*b := by
    intro x y
    have e : K (x+2*π,y) = K (x,y) := by simpa [K] using ck.torusMap_add_θ (x,y)
    simp only [Q,e,u.fx]
    ring
  have j : ∀ x y, Q (x,y+2*π) = Q (x,y)+2*π*(u.c-c) := by
    intro x y
    have e : K (x,y+2*π) = K (x,y) := by simpa [K] using ck.torusMap_add_φ (x,y)
    simp only [Q,e,u.fu]
    ring
  have cq : ContDiff ℝ 1 Q :=
    (u.af.contDiff.sub (contDiff_const.mul contDiff_snd)).sub cf
  obtain ⟨q,a⟩ := tilt_critical cq (contDiff_fst : ContDiff ℝ 1 (Prod.fst : Plane → ℝ))
    i j (fun _ _ => rfl) (fun _ _ => rfl)

  obtain ⟨r,pr,e⟩ := u.vel q
  let z₁ := (ξ,(1:ℝ))
  change fderiv ℝ K q z₁ = r • G (K q) at e
  have g : LocalGauge K G u.F q := by
    unfold LocalGauge
    convert (u.af q trivial).differentiableAt.hasFDerivAt using 1
    apply ContinuousLinearMap.ext
    exact u.pot q
  have l := subtract_longitude k p g c
  unfold LocalGauge at l
  have dk := k.contDiff_torusMap.differentiable (by norm_num)
  have act := l.sub ((d.differentiable one_ne_zero _).hasFDerivAt.comp q
    (dk q).hasFDerivAt)
  have r₁ := a z₁
  have r₂ := longitude dk p q z₁
  rw [(hasFDerivAt_fst (𝕜:=ℝ) (p:=q)).fderiv,show fderiv ℝ Q q = _ from act.fderiv] at r₁
  change fderiv ℝ (Forms.torusMap R z) q z₁ = _ at e
  rw [e,real_inner_smul_right] at r₂
  simp only [sub_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply,e,
    map_smul,smul_eq_mul] at r₁
  have b₁ := mul_lt_mul_of_pos_left (h q) pr
  change r * (s * ⟪toroidal (K q),G (K q)⟫) <
    r * (⟪adjusted G c (K q),G (K q)⟫ - fderiv ℝ f (K q) (G (K q))) at b₁
  rw [mul_left_comm,r₂,mul_one] at b₁
  change r * ⟪adjusted G c (K q),G (K q)⟫ - r * fderiv ℝ f (K q) (G (K q)) =
    b*ξ+(u.c-c)*1 at r₁
  linarith only [b₁,r₁]

end Collar

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
