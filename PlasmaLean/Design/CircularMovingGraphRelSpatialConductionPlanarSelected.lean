/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarCurrentPair

/-! # A nonvanishing paired conduction current at release -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Vacuum Forms Stress CoilControl CoilControl.SmoothBoundary
open PhaseData CurvedFace Fields.QSRank Design.RationalStellarator
variable {Ψ : Space ≃ₜ Space} {j : CurvedFace} {A B : ℝ → ℝ → ℝ}
    {F : Space → Space} {τ b c : ℝ}

variable (w : Device τ b) (x : Zone w.a c 1) (y : Zone w.a c 0.9)
    {α : Fin 6 → ℝ}

def lowerCoefficient (e φ : ℝ) :=
  total x e * |Stress.meridional (torusMap w.v.R w.v.z) w.v.G φ| / (32*π)

def transverse {q : AnglePoint} (r : AtPoint w x y e M P D Z L par α q) :=
  r.current ‖poloidal w.Ψ w.i q‖ ‖poloidal w.Ψ w.o q‖

def continuousTrace {q : AnglePoint} (r : AtPoint w x y e M P D Z L par α q) :=
  r.trace ‖poloidal w.Ψ w.i q‖ ‖poloidal w.Ψ w.o q‖

theorem large_coefficient (he : e ≠ 0) (φ : ℝ) :
    0 < lowerCoefficient w x e φ ∧
      ∃ s ∈ Icc 0 (2*π), 2*lowerCoefficient w x e φ < |coefficient w x y e (s,φ)| := by
  obtain ⟨u,n⟩ := launch_nonzero w x y he zero_lt_one φ
  have q : |launchImpulse w x y e 1 φ| = 8*π * lowerCoefficient w x e φ := by
    rw [u,lowerCoefficient]
    field_simp
    ring
  have p : 0 < 8*π * lowerCoefficient w x e φ := q ▸ abs_pos.mpr n
  have z := pos_of_mul_pos_right p (by positivity)
  refine ⟨z,?_⟩
  by_contra! k
  have j : ‖launchImpulse w x y e 1 φ‖ ≤ 2*lowerCoefficient w x e φ * |2*π-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [Real.norm_eq_abs]
    rw [uIoc_of_le (by positivity : (0:ℝ) ≤ 2*π)] at hs
    exact k s (Ioc_subset_Icc_self hs)
  rw [Real.norm_eq_abs,q,sub_zero,abs_of_pos (by positivity : (0:ℝ) < 2*π)] at j
  nlinarith

theorem trace_selected {q : AnglePoint} (r : AtPoint w x y e M P D Z L par α q)
    (m : Shared x y M P) (hc : par.c = c) (hq : par.q = 0.01)
    (hz : 22 ≤ Z) (cap : P ≤ L) (pos : ∀ i, 0 ≤ α i) :
    ContinuousOn (continuousTrace w x y r) (Icc 0 10) ∧
    transverse w x y r =ᵐ[volume.restrict (Ioc 0 10)] continuousTrace w x y r ∧
    Tendsto (fun h => continuousTrace w x y r h / h^2) (𝓝[>] 0)
      (𝓝 (coefficient w x y e q)) := by
  obtain ⟨u,v⟩ := r.trace_spec m hc hq hz cap ‖poloidal w.Ψ w.i q‖ ‖poloidal w.Ψ w.o q‖
  exact ⟨u,v,r.trace_limit m (by linarith) cap pos _ _⟩

private theorem persist {f g : ℝ → ℝ} {Q c : ℝ} (p : 0 < Q) (large : 2*Q < |c|)
    (same : f =ᵐ[volume.restrict (Ioc 0 10)] g)
    (lim : Tendsto (fun h => g h / h^2) (𝓝[>] 0) (𝓝 c)) :
    ∃ δ ∈ Ioc (0:ℝ) 10,
      (∀ t ∈ Ioc 0 δ, Q*t^2 < |g t|) ∧
        ∀ᵐ t ∂volume.restrict (Ioc 0 δ), Q*t^2 < |f t| := by
  have m : Q < |c| := by linarith
  obtain ⟨u,pu,j⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (lim.abs.eventually (lt_mem_nhds m))
  have v : min u (10:ℝ) ∈ Ioc 0 10 := ⟨lt_min pu (by norm_num),min_le_right _ _⟩
  have b : ∀ t ∈ Ioc 0 (min u 10), Q*t^2 < |g t| := by
    intro t ht
    have a : Q < |g t / t^2| := j ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
    rwa [abs_div,abs_of_nonneg (sq_nonneg t),lt_div_iff₀ (sq_pos_of_pos ht.1)] at a
  refine ⟨_,v,b,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right v.2)) same] with t ht eq
  rw [eq]
  exact b t ht

/-- For every corrected pair of faces and each toroidal label there is
a poloidal coordinate, fixed before solving either nonlinear kinetic
equation, at which the two transverse currents do not cancel. This holds
for every paired realization, with a common quantitative coefficient;
the opening time interval can depend on the realization. This is a
statement about the two planar, normal-coordinate columns at that label.
It makes no assertion about the three-dimensional current at finite
dilation or about an interchange of angular integration and limits. -/
theorem current_nonzero (m : Shared x y M P) (hc : par.c = c) (hq : par.q = 0.01)
    (ha : M ≤ par.A) (hz : 22 ≤ Z) (pos : ∀ i, 0 ≤ α i) (he : e ≠ 0) (φ : ℝ) :
    0 < lowerCoefficient w x e φ ∧
    ∃ s ∈ Icc 0 (2*π), ∃ D : ℝ, ∀ L, referenceCap e M P D 10 par ≤ L →
      Nonempty (AtPoint w x y e M P D Z L par α (s,φ)) ∧
      ∀ r : AtPoint w x y e M P D Z L par α (s,φ),
        ContinuousOn (continuousTrace w x y r) (Icc 0 10) ∧
        transverse w x y r =ᵐ[volume.restrict (Ioc 0 10)] continuousTrace w x y r ∧
        Tendsto (fun h => continuousTrace w x y r h / h^2) (𝓝[>] 0)
          (𝓝 (coefficient w x y e (s,φ))) ∧
        ∃ δ ∈ Ioc (0:ℝ) 10,
          (∀ t ∈ Ioc 0 δ, lowerCoefficient w x e φ * t^2 < |continuousTrace w x y r t|) ∧
          ∀ᵐ t ∂volume.restrict (Ioc 0 δ), lowerCoefficient w x e φ * t^2 < |transverse w x y r t| := by
  obtain ⟨p,z,hz',k⟩ := large_coefficient w x y he φ
  obtain ⟨D,u⟩ := common_bound w φ
  refine ⟨p,z,hz',D,?_⟩
  intro L large
  refine ⟨pair_exists m hc hq ha (by linarith) large pos (u z hz').1 (u z hz').2,?_⟩
  intro r
  have cap := (referenceCap_lt _ _ _ _ _ _).le.trans large
  obtain ⟨a,b,c⟩ := trace_selected w x y r m hc hq hz cap pos
  exact ⟨a,b,c,persist p k b c⟩

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
