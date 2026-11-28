import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

namespace Graceful15

/-- A finite family with injective integer codes lying in a closed interval. -/
structure CodeBlock {α : Type*} (code : α → ℕ) (n lo hi : ℕ) where
  get : Fin n → α
  uniqueCode : Function.Injective (fun i => code (get i))
  inside : ∀ i, lo ≤ code (get i) ∧ code (get i) ≤ hi
  interval : lo ≤ hi

namespace CodeBlock

def one {α : Type*} (code : α → ℕ) (a : α) : CodeBlock code 1 (code a) (code a) :=
  ⟨fun _ => a, fun {_ _} _ => Subsingleton.elim _ _, fun _ => ⟨le_rfl,le_rfl⟩,le_rfl⟩

private def joined {α : Type*} {n m : ℕ} (l : Fin n → α) (r : Fin m → α)
    (i : Fin (n+m)) : α :=
  if h : i.val<n then l ⟨i.val,h⟩ else r ⟨i.val-n,by have := i.isLt; omega⟩

def append {α : Type*} {code : α → ℕ} {n m a b c d : ℕ}
    (l : CodeBlock code n a b) (r : CodeBlock code m c d) (gap : b<c) :
    CodeBlock code (n+m) a d where
  get := joined l.get r.get
  interval := l.interval.trans (gap.le.trans r.interval)
  inside i := by
    by_cases h : i.val<n
    · rw [joined,dite_eq_left h]
      exact ⟨(l.inside _).1,(l.inside _).2.trans (gap.le.trans r.interval)⟩
    · rw [joined,dite_eq_right h]
      exact ⟨l.interval.trans (gap.le.trans (r.inside _).1),(r.inside _).2⟩
  uniqueCode := by
    intro i j eq
    by_cases hi : i.val<n <;> by_cases hj : j.val<n
    · have same := l.uniqueCode (by simpa only [joined,dite_eq_left hi,dite_eq_left hj] using eq)
      exact Fin.ext (congrArg (@Fin.val n) same)
    · simp only [joined,dite_eq_left hi,dite_eq_right hj] at eq
      exact False.elim ((ne_of_lt (((l.inside _).2.trans_lt gap).trans_le (r.inside _).1)) eq)
    · simp only [joined,dite_eq_right hi,dite_eq_left hj] at eq
      exact False.elim ((ne_of_lt (((l.inside _).2.trans_lt gap).trans_le (r.inside _).1)) eq.symm)
    · have same := r.uniqueCode (by simpa only [joined,dite_eq_right hi,dite_eq_right hj] using eq)
      have val := congrArg Fin.val same
      change i.val-n=j.val-n at val
      exact Fin.ext (by omega)

#print axioms append
end CodeBlock
end Graceful15
