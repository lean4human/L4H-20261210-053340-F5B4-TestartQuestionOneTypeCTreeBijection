-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Combinatorics.PriorityLattice.TestartTraversal

open D5.S3.Combinatorics.PriorityLattice
open D5.S3.Combinatorics.PriorityLattice.TestartTreeCode
open D5.S3.Combinatorics.PriorityLattice.TestartTraversal

private theorem testartParentValue {n : ℕ} (t : NativeTree n) (i : Fin n) :
    (t.val.parent i.succ).map Fin.val =
      some ((IntervalForestBasic.treeEquivCode n t i).val) := by
  simpa only [Equiv.symm_apply_apply] using
    native_parent_code (IntervalForestBasic.treeEquivCode n t) i

private theorem testartInternalCode {n : ℕ} (t : NativeTree n) (v : Fin (n + 1)) :
    TestartTarget.Internal (IntervalForestBasic.treeEquivCode n t) v ↔ Internal t v := by
  have childValue (i : Fin n) :
      (IntervalForestBasic.treeEquivCode n t i).val = v.val ↔
        (t.val.parent i.succ).map Fin.val = some v.val := by
    rw [testartParentValue t i, Option.some.injEq]
  have child (i : Fin n) :
      (IntervalForestBasic.treeEquivCode n t i).val = v.val ↔
        t.val.parent i.succ = some v := by
    rw [childValue i]
    cases hp : t.val.parent i.succ with
    | none => simp
    | some p =>
        simpa only [Option.map_some, Option.some.injEq] using
          (show p.val = v.val ↔ p = v from ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩)
  unfold TestartTarget.Internal Internal
  first
  | exact exists_congr child
  | exact exists_congr childValue
  | change (∃ i : Fin n, (IntervalForestBasic.treeEquivCode n t i).val = v.val) ↔
        ∃ j : Fin (n + 1), t.val.parent j = some v
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i.succ, (child i).mp hi⟩
    · rintro ⟨j, hj⟩
      refine Fin.cases
        (motive := fun j => t.val.parent j = some v →
          ∃ i : Fin n, (IntervalForestBasic.treeEquivCode n t i).val = v.val)
        ?_ (fun i hi => ⟨i, (child i).mpr hi⟩) j hj
      rw [IntervalForestBasic.IntervalForest.parent_zero]
      simp

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro a b ha hb
  let n := a + b - 1
  let e := IntervalForestBasic.treeEquivCode n
  let forward : TestartTarget.Tree n → Equiv.Perm (Fin n) := fun t => F (e.symm t)
  let reverse : Equiv.Perm (Fin n) → TestartTarget.Tree n := fun s => e (H s)
  let nativeInput (t : TestartTarget.Tree n) (ht : TestartTarget.IsTreeClass a t) :
      TreeClass a b := ⟨e.symm t, by
        intro v
        exact (testartInternalCode (e.symm t) v).symm.trans
          (by simpa only [e, Equiv.apply_symm_apply] using ht v)⟩
  obtain ⟨hForward, hReverse, hIntoPerm, hIntoTree, hLeft, hRight⟩ :=
    TestartTraversal.result a b ha hb
  refine ⟨forward, reverse, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    let native := e.symm t
    let code := IntervalForestBasic.treeEquivCode n native
    obtain ⟨hChildren, hDecreasing, hDfs, hCycles, _, hDual⟩ := hForward native
    refine ⟨children n code, preorder n code, nativeEquiv n native,
      ?_, hDecreasing, hDfs, hCycles, reflectPositions n, hDual⟩
    have hCode : code = t := e.apply_symm_apply t
    have hParent (i : Fin n) :
        (native.val.parent i.succ).map Fin.val = some (t i).val := by
      calc
        _ = some (code i).val := testartParentValue native i
        _ = some (t i).val :=
          congrArg (fun p : TestartTarget.Tree n => some (p i).val) hCode
    intro r c
    constructor
    · intro hc
      obtain ⟨i, hi, hp⟩ := (hChildren r c).mp hc
      exact ⟨i, hi, Option.some.inj ((hParent i).symm.trans hp)⟩
    · rintro ⟨i, hi, hp⟩
      exact (hChildren r c).mpr ⟨i, hi, (hParent i).trans (congrArg some hp)⟩
  · intro s
    obtain ⟨hWords, hParents, hSmaller, _⟩ := hReverse s
    refine ⟨dual s, permutationWords (dual s), ⟨reflectPositions n, dual_formula s⟩,
      hWords, ?_⟩
    intro w hw i hi
    have hValue : (reverse s i).val =
        parentLookup (permutationWords (dual s)) (i.val + 1) := by
      exact Option.some.inj ((testartParentValue (H s) i).symm.trans (hParents i))
    rw [hValue]
    exact hSmaller w hw (i.val + 1) hi
  · intro t ht
    exact hIntoPerm (nativeInput t ht)
  · intro s hs v
    exact (testartInternalCode (H s) v).trans (hIntoTree ⟨s, hs⟩ v)
  · intro t ht
    change e (H (F (e.symm t))) = t
    rw [show H (F (e.symm t)) = e.symm t from hLeft (nativeInput t ht)]
    exact e.apply_symm_apply t
  · intro s hs
    change F (e.symm (e (H s))) = s
    rw [e.symm_apply_apply]
    exact hRight ⟨s, hs⟩
