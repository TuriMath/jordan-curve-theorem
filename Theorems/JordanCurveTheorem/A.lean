import Mathlib

/-!
# Jordan curve theorem: statement A (Noether)

Source (Wikipedia, "Jordan curve theorem", quoted in TuriMath/jordan-curve-theorem#1):

> every simple closed curve in the plane (known as a Jordan curve) divides the plane into two regions:
> the interior, bounded by the curve, and an unbounded exterior, containing all of the nearby and
> faraway exterior points. Every continuous path connecting a point of one region to a point of the
> other must intersect the curve somewhere.

Definition from the same page: a Jordan curve is the image `C` of an injective continuous map of a
circle into the plane, `φ : S¹ → ℝ²`.
-/

namespace TuriMath.JordanCurveTheorem.A

/-- The plane `ℝ²`, with its usual (Euclidean) topology and metric. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- **Jordan curve theorem.**

Mapping from the source to the Lean, one line each:
* "simple closed curve in the plane (a Jordan curve)" / "image `C` of an injective continuous map
  `φ : S¹ → ℝ²`": `φ : Circle → Plane` with `Continuous φ` and `Function.Injective φ`; the curve is
  `Set.range φ`. `Circle` is Mathlib's unit circle `S¹` (in `ℂ`); `Plane` is
  `EuclideanSpace ℝ (Fin 2)`, i.e. `ℝ²` with its usual topology.
  No polygonal or smooth restriction.
* "divides the plane into two regions": `U` and `V` are connected components of the complement
  `(Set.range φ)ᶜ` (each is `connectedComponentIn (Set.range φ)ᶜ p` for a point `p` off the curve),
  and every point off the curve lies in `U ∪ V`; so the complement has these two components and no
  other.
* "the interior, bounded by the curve": `U` is bounded, `Bornology.IsBounded U`. I read "bounded by
  the curve" as "the bounded region enclosed by the curve", not as the extra claim
  `frontier U = Set.range φ`, which the quote does not state.
* "an unbounded exterior": `V` is not bounded, `¬ Bornology.IsBounded V`. ("Containing all of the
  nearby and faraway exterior points" is description: being the unique other component of the
  complement and unbounded is what it says.) Bounded vs unbounded also forces `U ≠ V`, so there are
  exactly two components (see `two_regions` below).
* "Every continuous path connecting a point of one region to a point of the other must intersect
  the curve somewhere": for every `a ∈ U`, `b ∈ V` and every continuous path `γ : Path a b`
  (Mathlib's continuous map `[0,1] → Plane` from `a` to `b`), some `γ t` lies on the curve. Paths
  from `V` to `U` are covered by reversing (`Path.symm`); I state both directions anyway, to match
  "one region ... the other" literally.
-/
def Statement : Prop :=
  ∀ φ : Circle → Plane, Continuous φ → Function.Injective φ →
    ∃ U V : Set Plane,
      (∃ x ∈ (Set.range φ)ᶜ, U = connectedComponentIn (Set.range φ)ᶜ x) ∧
      (∃ y ∈ (Set.range φ)ᶜ, V = connectedComponentIn (Set.range φ)ᶜ y) ∧
      (Set.range φ)ᶜ ⊆ U ∪ V ∧
      Bornology.IsBounded U ∧
      ¬ Bornology.IsBounded V ∧
      (∀ a ∈ U, ∀ b ∈ V, ∀ γ : Path a b, ∃ t, γ t ∈ Set.range φ) ∧
      (∀ a ∈ V, ∀ b ∈ U, ∀ γ : Path a b, ∃ t, γ t ∈ Set.range φ)

/-! ## Sanity section -/

/-- Interior and exterior, as the conclusion defines them, are non-empty and different:
each is the component of a point off the curve (so contains it), and one is bounded while the other
is not. -/
theorem two_regions (C U V : Set Plane)
    (hU : ∃ x ∈ Cᶜ, U = connectedComponentIn Cᶜ x)
    (hV : ∃ y ∈ Cᶜ, V = connectedComponentIn Cᶜ y)
    (hUb : Bornology.IsBounded U) (hVb : ¬ Bornology.IsBounded V) :
    U.Nonempty ∧ V.Nonempty ∧ U ≠ V := by
  obtain ⟨x, hx, rfl⟩ := hU
  obtain ⟨y, hy, rfl⟩ := hV
  refine ⟨⟨x, mem_connectedComponentIn hx⟩, ⟨y, mem_connectedComponentIn hy⟩, ?_⟩
  intro h
  exact hVb (h ▸ hUb)

/-- The standard identification `ℂ ≃ ℝ²`, used to build the unit circle as a Jordan curve. -/
noncomputable def toPlane : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

/-- The unit circle in the plane. -/
noncomputable def unitCircle : Circle → Plane := fun z => toPlane (z : ℂ)

/-- The hypotheses can all hold at once: the unit circle is continuous and injective. -/
example : Continuous unitCircle ∧ Function.Injective unitCircle :=
  ⟨toPlane.continuous.comp continuous_subtype_val,
   toPlane.injective.comp Subtype.val_injective⟩

lemma norm_unitCircle (z : Circle) : ‖unitCircle z‖ = 1 := by
  simp [unitCircle]

lemma range_unitCircle : Set.range unitCircle = Metric.sphere (0 : Plane) 1 := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    simp [norm_unitCircle]
  · intro hp
    have hp' : ‖toPlane.symm p‖ = 1 := by simpa using hp
    refine ⟨⟨toPlane.symm p, by simpa [Submonoid.unitSphere] using hp'⟩, ?_⟩
    simp [unitCircle]

/-- For the unit circle, the component of `0` (the interior) is bounded. -/
example : Bornology.IsBounded
    (connectedComponentIn (Set.range unitCircle)ᶜ (0 : Plane)) := by
  have h0 : (0 : Plane) ∈ (Set.range unitCircle)ᶜ := by simp [range_unitCircle]
  have hsub : connectedComponentIn (Set.range unitCircle)ᶜ (0 : Plane) ⊆ Metric.ball 0 1 := by
    have hcov : (Set.range unitCircle)ᶜ ⊆ Metric.ball (0 : Plane) 1 ∪ (Metric.closedBall 0 1)ᶜ := by
      intro p hp
      simp only [range_unitCircle, Set.mem_compl_iff, Metric.mem_sphere, dist_zero_right] at hp
      simp only [Set.mem_union, Metric.mem_ball, Set.mem_compl_iff, Metric.mem_closedBall,
        dist_zero_right, not_le]
      exact lt_or_gt_of_ne hp
    rcases isPreconnected_connectedComponentIn.subset_or_subset Metric.isOpen_ball
        Metric.isClosed_closedBall.isOpen_compl
        (Set.disjoint_left.2 fun p hp hq => hq (Metric.ball_subset_closedBall hp))
        ((connectedComponentIn_subset _ _).trans hcov) with h | h
    · exact h
    · exfalso
      have := h (mem_connectedComponentIn h0)
      simp at this
  exact Metric.isBounded_ball.subset hsub

/-- For the unit circle, the component of the point `2` (the exterior) is unbounded: it contains
the ray `{t | 1 < t}` on the first axis. -/
example : ¬ Bornology.IsBounded
    (connectedComponentIn (Set.range unitCircle)ᶜ (toPlane 2)) := by
  set R : Set Plane := (fun t : ℝ => toPlane (t : ℂ)) '' Set.Ioi 1
  have hRc : IsPreconnected R :=
    isPreconnected_Ioi.image _
      ((toPlane.continuous.comp Complex.continuous_ofReal).continuousOn)
  have hRsub : R ⊆ (Set.range unitCircle)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [range_unitCircle, Set.mem_compl_iff, Metric.mem_sphere, dist_zero_right,
      LinearIsometryEquiv.norm_map, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (lt_trans one_pos ht)]
    exact ht.ne'
  have h2 : toPlane 2 ∈ R := ⟨2, by norm_num, by simp⟩
  have hR : R ⊆ connectedComponentIn (Set.range unitCircle)ᶜ (toPlane 2) :=
    hRc.subset_connectedComponentIn h2 hRsub
  intro hb
  obtain ⟨M, hM⟩ := (hb.subset hR).exists_norm_le
  have hmem : toPlane ((max 2 (M + 1) : ℝ) : ℂ) ∈ R :=
    ⟨max 2 (M + 1), lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _), rfl⟩
  have := hM _ hmem
  simp only [LinearIsometryEquiv.norm_map, Complex.norm_real, Real.norm_eq_abs] at this
  have hpos : (0 : ℝ) < max 2 (M + 1) :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
  rw [abs_of_pos hpos] at this
  linarith [le_max_right 2 (M + 1)]

end TuriMath.JordanCurveTheorem.A
