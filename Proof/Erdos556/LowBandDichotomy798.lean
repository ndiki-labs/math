module
import all Erdos556.SeparatedBand798
import all Erdos556.JWitnessRecruitment798

/-! Private #556, Christian Hissibini.
Source r85, threshold798 / recruitment inherited from threshold1323:
failure of the low-family cap supplies exactly m+5 real witnesses. Their
codegree306 graph is either3-connected in the finite-cut definition below,
or admits at most2 removed witnesses and two genuine nonempty blocks whose
internal codegrees exceed m+7 in both colours. Closing either branch under
cycle-freeness remains OPEN; in particular no Hamilton-connectedness theorem
is assumed here under another name.
-/
namespace Erdos556.LowBandDichotomy798

open CommonNeighbourPools ReserveWindow798 JWitnessRecruitment798 LowBandStructure798

def Separation (edge : V → V → Prop) (vertices removed left right : List V) : Prop :=
  removed.length ≤ 2 ∧ (removed++left++right).Perm vertices ∧ left ≠ [] ∧ right ≠ [] ∧
    ∀ u ∈ left, ∀ v ∈ right, ¬ edge u v

/-- Three vertex connectivity by absence of a nontrivial cut after at most
two deletions. Lists in each cut partition the original real vertices.
This is a definition, not a theorem granting Hamilton-connectedness.
-/
def ThreeConnected (edge : V → V → Prop) (vertices : List V) : Prop :=
  4 ≤ vertices.length ∧ ¬ ∃ removed left right, Separation edge vertices removed left right

theorem failure_family {N : Nat} (m : Nat) (vertices witnesses : List (Fin N))
    (colour : EdgeColouring N) (c : Fin 3)
    (failure : ¬ LowFamilyCap vertices witnesses colour c m) :
    ∃ family : List (Fin N), family.Nodup ∧ family ⊆ witnesses ∧ family.length=m+5 ∧
      ∀ u ∈ family, 1000*vertices.length ≤ 2000*(neighbours vertices colour c u).length+740*m := by
  classical
  have found : ∃ xs : List (Fin N), xs.Nodup ∧ xs ⊆ witnesses ∧
      (∀ u ∈ xs, 1000*vertices.length ≤ 2000*(neighbours vertices colour c u).length+740*m) ∧
      m+4 < xs.length := by
    apply Classical.byContradiction
    intro absent
    apply failure
    intro xs distinct subset band
    apply Nat.le_of_not_lt
    intro many
    exact absent ⟨xs, distinct, subset, band, many⟩
  obtain ⟨xs, distinct, subset, band, many⟩ := found
  refine ⟨xs.take (m+5), (List.take_sublist _ xs).nodup distinct,
    (fun _ hx => subset (List.mem_of_mem_take hx)), ?_, ?_⟩
  · simp
    omega
  · intro u hu
    exact band u (List.mem_of_mem_take hu)

theorem recruitment_split {N : Nat} (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (red green : Fin 3)
    (distinct : family.Nodup) (size : family.length=m+5)
    (band : ∀ u ∈ family, 1000*vertices.length ≤
      2000*(neighbours vertices colour green u).length+740*m)
    (cut : ∀ u ∈ family, ∀ x ∈ vertices, colour u x=red ∨ colour u x=green)
    (cutOrder : 2*(minimumOrder m+134) ≤ vertices.length) :
    ThreeConnected (Strong vertices colour green 306) family ∨
      ∃ removed left right : List (Fin N),
        Separation (Strong vertices colour green 306) family removed left right ∧
        m+3 ≤ left.length+right.length ∧
        (∀ u ∈ left, ∀ v ∈ left,
          m+8 ≤ (common vertices colour green u v).length ∧
          m+8 ≤ (common vertices colour red u v).length) ∧
        (∀ u ∈ right, ∀ v ∈ right,
          m+8 ≤ (common vertices colour green u v).length ∧
          m+8 ≤ (common vertices colour red u v).length) := by
  classical
  by_cases connected : ThreeConnected (Strong vertices colour green 306) family
  · exact Or.inl connected
  · have cardinal : 4 ≤ family.length := by omega
    have found : ∃ removed left right, Separation (Strong vertices colour green 306) family removed left right := by
      apply Classical.byContradiction
      intro absent
      exact connected ⟨cardinal, absent⟩
    obtain ⟨removed, left, right, sep⟩ := found
    have allDistinct := sep.2.1.symm.nodup distinct
    have tailDistinct : (left++right).Nodup :=
      (List.nodup_append.mp (by simpa only [List.append_assoc] using allDistinct)).2.1
    have apart := (List.nodup_append.mp tailDistinct).2.2
    have inFamily : (left++right) ⊆ family := by
      intro u hu
      apply sep.2.1.mem_iff.mp
      simpa only [List.append_assoc] using List.mem_append_right removed hu
    have smallCross : ∀ u ∈ left, ∀ v ∈ right,
        (common vertices colour green u v).length ≤ 305 := by
      intro u hu v hv
      apply Nat.le_of_not_lt
      intro many
      exact sep.2.2.2.2 u hu v hv ⟨apart u hu v hv, by omega⟩
    let a := left.head sep.2.2.1
    let b := right.head sep.2.2.2.1
    have internal := SeparatedBand798.separated_both_colours m lower upper vertices left right colour
      red green a b (List.head_mem _) (List.head_mem _) (fun u hu => band u (inFamily hu))
      (fun u hu => cut u (inFamily hu)) smallCross cutOrder
    have count := sep.2.1.length_eq
    simp only [List.length_append] at count
    exact Or.inr ⟨removed, left, right, sep, by have removedFew := sep.1; omega, internal⟩

end Erdos556.LowBandDichotomy798
