import Mathlib

/-- The child at index i has label i + 1 and a parent with smaller label. -/
abbrev TestartTarget.Tree (n : ℕ) := (i : Fin n) → Fin (i.val + 1)

def TestartTarget.Internal {n : ℕ} (t : TestartTarget.Tree n) (v : Fin (n + 1)) : Prop :=
  ∃ i : Fin n, (t i).val = v.val

def TestartTarget.IsTreeClass {n : ℕ} (a : ℕ) (t : TestartTarget.Tree n) : Prop :=
  ∀ v, TestartTarget.Internal t v ↔ v.val < a

def TestartTarget.IsPermClass {n : ℕ} (b : ℕ) (s : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, i < s i ↔ i.val + 1 < b

/-- The words partition the positive labels, start at their minima, and follow
the directed cycles, including singleton cycles. -/
def TestartTarget.CycleWords {n : ℕ} (s : Equiv.Perm (Fin n))
    (words : List (List ℕ)) : Prop :=
  words.flatten.Perm (List.range' 1 n) ∧
  (∀ w ∈ words, ∃ r tail, w = r :: tail ∧ ∀ x ∈ tail, r < x) ∧
  ∀ w ∈ words, ∀ i : Fin n, ∀ hi : i.val + 1 ∈ w,
    (s i).val + 1 = w.next (i.val + 1) hi

def TestartTarget.Dual {n : ℕ} (s output : Equiv.Perm (Fin n)) : Prop :=
  ∃ reflect : Fin n → Fin n, ∀ i : Fin n,
    (reflect i).val + 1 = (if i.val + 1 < n then n - (i.val + 1) else n) ∧
    (output i).val + 1 = n + 1 - ((s (reflect i)).val + 1)

def TestartTarget.ForwardSpec {n : ℕ} (t : TestartTarget.Tree n)
    (s : Equiv.Perm (Fin n)) : Prop :=
  ∃ children preorder : ℕ → List ℕ, ∃ cycles : Equiv.Perm (Fin n),
    (∀ r c, c ∈ children r ↔ ∃ i : Fin n, i.val + 1 = c ∧ (t i).val = r) ∧
    (∀ r, (children r).Pairwise (fun x y => y < x)) ∧
    (∀ r ≤ n, preorder r = r :: (children r).flatMap preorder) ∧
    TestartTarget.CycleWords cycles ((children 0).map preorder) ∧
    TestartTarget.Dual cycles s

def TestartTarget.RightmostSmaller (v : ℕ) (letters : List ℕ) (parent : ℕ) : Prop :=
  (parent = 0 ∧ ∀ x ∈ letters, v ≤ x) ∨
  ∃ before after, letters = before ++ parent :: after ∧
    parent < v ∧ ∀ x ∈ after, v ≤ x

def TestartTarget.ReverseSpec {n : ℕ} (s : Equiv.Perm (Fin n))
    (t : TestartTarget.Tree n) : Prop :=
  ∃ cycles : Equiv.Perm (Fin n), ∃ words : List (List ℕ),
    TestartTarget.Dual s cycles ∧ TestartTarget.CycleWords cycles words ∧
    ∀ w ∈ words, ∀ i : Fin n, i.val + 1 ∈ w →
      TestartTarget.RightmostSmaller (i.val + 1)
        (w.takeWhile (fun x => x ≠ i.val + 1)) (t i).val

def wishpool_target_prop : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    let n := a + b - 1
    ∃ F : TestartTarget.Tree n → Equiv.Perm (Fin n),
    ∃ H : Equiv.Perm (Fin n) → TestartTarget.Tree n,
      (∀ t, TestartTarget.ForwardSpec t (F t)) ∧
      (∀ s, TestartTarget.ReverseSpec s (H s)) ∧
      (∀ t, TestartTarget.IsTreeClass a t → TestartTarget.IsPermClass b (F t)) ∧
      (∀ s, TestartTarget.IsPermClass b s → TestartTarget.IsTreeClass a (H s)) ∧
      (∀ t, TestartTarget.IsTreeClass a t → H (F t) = t) ∧
      (∀ s, TestartTarget.IsPermClass b s → F (H s) = s)
