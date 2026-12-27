/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnReactionCompare
public import PlasmaLean.Design.CircularMovingGraphRelRadialSymmetry

/-! # Orthogonal covariance of physical cell reactions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Sheet
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer Flight Flight.Species
open scoped ENNReal
open scoped RealInnerProductSpace ContDiff

variable (R : Space ≃ₗᵢ[ℝ] Space) {P : Parameters} {u : Cell} {C L : ℝ}

theorem preserving : MeasurePreserving (Prod.map (id : Fin 6 → Fin 6) R) Species.μ Species.μ :=
  (MeasurePreserving.id _).prod R.measurePreserving

def rotate : Cell →ₗᵢ[ℝ] Cell := Lp.compMeasurePreservingₗᵢ ℝ _ (preserving R)

theorem rotate_ae (u : Cell) :
    ⇑(rotate R u) =ᵐ[Species.μ] fun z => u (z.1,R z.2) :=
  Lp.coeFn_compMeasurePreserving _ _

theorem rotate_slot (u : Cell) (i : Fin 6) :
    ∀ᵐ x ∂volume, rotate R u (i,x) = u (i,R x) :=
  species_ae (rotate_ae R u) i

theorem packed (h : Kinetic.Packed P C L u) : Kinetic.Packed P C L (rotate R u) := by
  have a := (preserving R).quasiMeasurePreserving
  refine ⟨h.nonneg,?_,?_,?_⟩
  · filter_upwards [rotate_ae R u,a.ae h.box] with z e b
    rw [e]
    exact b
  · filter_upwards [rotate_ae R u,a.ae h.fuel] with z e b
    rw [e]
    exact b
  filter_upwards [rotate_ae R u,a.ae h.support] with z e b
  rw [e]
  intro m
  apply b
  simpa only [mem_closedBall_zero_iff,Prod.map_snd,R.norm_map] using m

theorem rate (c q : ℝ) (z : Space × Space) :
    scaledRate c q (rotatePair R z) = scaledRate c q z := by
  unfold scaledRate Local.accepted Kernel.nuclear Kernel.energy
  rw [labW_rotate,flux_rotate]
  simp only [quadratic,rotatePair,R.norm_map]

theorem score_covariant (P : Parameters) (u : Cell) {W W' : Space × Space → ℝ}
    (h : ∀ z, W z = W' (rotatePair R z)) :
    rawScore P W (rotate R u) = rawScore P W' u := by
  have mp : MeasurePreserving (rotatePair R) (volume.prod volume) (volume.prod volume) :=
    R.measurePreserving.prod R.measurePreserving
  have emb : MeasurableEmbedding (rotatePair R) :=
    R.toHomeomorph.measurableEmbedding.prodMap R.toHomeomorph.measurableEmbedding
  unfold rawScore count
  refine Eq.trans ?_ (mp.integral_comp emb _)
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (rotate_slot R u 0),
    Measure.quasiMeasurePreserving_snd.ae (rotate_slot R u 1)] with z i j
  simp only [pairDensity,Pi.mul_apply,i,j,rate,h]
  rfl

theorem cov_alpha (z : Space × Space) (w : Direction) :
    alpha (rotatePair R z) (onDirections R w) = R (alpha z w) := by
  simp only [alpha,labW_rotate]
  rw [← boost_rotate,map_smul]
  rfl

theorem cov_neutron (z : Space × Space) (w : Direction) :
    neutron (rotatePair R z) (onDirections R w) = R (neutron z w) := by
  simp only [neutron,labW_rotate]
  rw [← boost_rotate,map_neg,map_smul]
  rfl

theorem cov_observe {out : Outcome} (cov : ∀ z w,
    out (rotatePair R z) (onDirections R w) = R (out z w)) (f : Space → ℝ)
    (z : Space × Space) :
    Local.observe out f (rotatePair R z) = Local.observe out (f ∘ R) z := by
  unfold Local.observe
  rw [← (isotropic_preserving R).integral_comp (onDirections R).measurableEmbedding
    (fun w => f (out (rotatePair R z) w))]
  simp only [cov,Function.comp_apply]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Sheet
