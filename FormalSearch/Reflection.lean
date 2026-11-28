import PrefixBatch

namespace Graceful15.FormalSearch

def mirror {m : Nat} (x : Mark m) : Mark m := ⟨m-x.val,by omega⟩

@[simp] theorem mirror_mirror {m : Nat} (x : Mark m) : mirror (mirror x) = x := by
  apply Fin.ext
  change m-(m-x.val)=x.val
  have := x.isLt
  omega

theorem mirror_injective {m : Nat} : Function.Injective (mirror (m:=m)) :=
  fun _ _ h => by simpa using congrArg mirror h

@[simp] theorem mirror_eq_mirror {m : Nat} {x y : Mark m} : mirror x = mirror y ↔ x = y :=
  mirror_injective.eq_iff

def Realization.reflect {n m k} (s : Realization n m k) : Realization n m k where
  marks := s.marks.image mirror
  card_marks := (Finset.card_image_of_injective _ mirror_injective).trans s.card_marks
  edge := fun d => (mirror (s.edge d).2,mirror (s.edge d).1)
  endpoints := fun d => ⟨Finset.mem_image_of_mem _ (s.endpoints d).2, Finset.mem_image_of_mem _ (s.endpoints d).1⟩
  ordered := by
    intro d
    have h := s.ordered d
    have hi := (s.edge d).1.isLt
    have hj := (s.edge d).2.isLt
    change (s.edge d).1.val < (s.edge d).2.val at h
    change m-(s.edge d).2.val < m-(s.edge d).1.val
    omega
  weight := by
    intro d
    have h := s.weight d
    rw [Nat.dist_eq_sub_of_le (s.ordered d).le] at h
    have hi := (s.edge d).1.isLt
    have hj := (s.edge d).2.isLt
    have ord : (s.edge d).1.val < (s.edge d).2.val := s.ordered d
    change Nat.dist (m-(s.edge d).2.val) (m-(s.edge d).1.val) = d.val+1
    rw [Nat.dist_eq_sub_of_le (by omega)]
    omega
  degree := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have he : incident (fun d => (mirror (s.edge d).2,mirror (s.edge d).1)) (mirror y) =
        incident s.edge y := by
      ext d
      simp [incident,or_comm]
    rw [he,s.degree _ hy]

@[simp] theorem mem_reflect_marks {n m k} (s : Realization n m k) (x : Mark m) :
    x ∈ s.reflect.marks ↔ mirror x ∈ s.marks := by
  change x ∈ s.marks.image mirror ↔ mirror x ∈ s.marks
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    simpa using hy
  · intro hx
    exact Finset.mem_image.mpr ⟨mirror x,hx,mirror_mirror x⟩

namespace BitTree

/-- The candidate reflected assignment may reorder the endpoint decisions. -/
def mirrorMatch {m : Nat} (ps rs : Pins m) : Bool :=
  rs.all fun t => decide ((mirror t.1,t.2) ∈ ps)

theorem fits_reflect {n m k} {s : Realization n m k} {ps rs : Pins m}
    (hc : mirrorMatch ps rs = true) (hp : Fits s ps) : Fits s.reflect rs := by
  intro x b hb
  have seen := List.all_eq_true.mp hc (x,b) hb
  have ht := hp (mirror x) b (of_decide_eq_true seen)
  exact ht.trans (mem_reflect_marks s x).symm

structure ProvedPrefix (n m k fixed : Nat) where
  code : Fin (4^fixed)
  excludes : ∀ s : Realization n m k, ¬ Fits s (prefixPins m fixed code.val)

def ProvedPrefix.reflected {n m k fixed} (c : ProvedPrefix n m k fixed) (other : Fin (4^fixed))
    (h : mirrorMatch (prefixPins m fixed other.val) (prefixPins m fixed c.code.val) = true) :
    ProvedPrefix n m k fixed :=
  ⟨other,fun s fit => c.excludes s.reflect (fits_reflect h fit)⟩

end BitTree
end Graceful15.FormalSearch
