module
import all C7ThirteenTenExterior
import all C13PathsOnDisjointSets

/-! Paths in the ten-rim and the actual exterior combine to constrain
the parity and coincidence of exterior attachments. -/
namespace Erdos556External.C7TenRimSplices

open RamseyC9 ExteriorBlockReduction C7ThirteenTenExterior
open C7TenRimPorts (ParityCut)
open C13PathsOnDisjointSets (On connect)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem inside_outside (a : Fin 10) (u : Fin 3) : inside a≠outside u := by
  intro same
  have equal := congrArg Fin.val same
  change a.val=10+u.val at equal
  omega

theorem outside_injective : Function.Injective outside := by
  intro u v eq
  apply Fin.ext
  have equal := congrArg Fin.val eq
  change 10+u.val=10+v.val at equal
  omega

theorem attach (G : Graph 13) (u : Fin 3) (a : Fin 10) :
    a∈contacts G u ↔ G.Adj (inside a) (outside u) := by
  classical
  change a∈Finset.univ.filter (fun i=>G.Adj (inside i) (outside u)) ↔ _
  simp

private theorem apart : Disjoint (Set.range inside) (Set.range outside) :=
  Set.disjoint_left.mpr (fun _ ⟨a,ha⟩ ⟨u,hu⟩=>inside_outside a u (ha.trans hu.symm))

private def inRim {G : Graph 13} {k : Nat} {a b : Fin 10}
    (P : (clip G).SimplePath k a b) : On G k (inside a) (inside b) (Set.range inside) :=
  ⟨⟨inside∘P.vertex,(Fin.castLEEmb (by decide : 10≤13)).injective.comp P.injective,
    congrArg inside P.first,congrArg inside P.last,P.consecutive⟩,fun i=>⟨P.vertex i,rfl⟩⟩

private def point (G : Graph 13) (x : Fin 3) : On G 0 (outside x) (outside x) (Set.range outside) :=
  ⟨Graph.SimplePath.single G _,fun _=>⟨x,rfl⟩⟩

private def extend {G : Graph 13} {k : Nat} {x y z : Fin 3}
    (P : On G k (outside x) (outside y) (Set.range outside))
    (fresh : ∀ i,P.path.vertex i≠outside z) (edge : G.Adj (outside y) (outside z)) :
    On G (k+1) (outside x) (outside z) (Set.range outside) := by
  let Q := P.path.snoc (outside z) fresh edge
  refine ⟨Q,?_⟩
  intro i
  induction i using Fin.lastCases with
  | last => exact ⟨z,Q.last.symm⟩
  | cast i => simpa [Q,Graph.SimplePath.snoc] using P.contained i

private theorem closes {G : Graph 13} {k l : Nat} {a b : Fin 10} {u v : Fin 3}
    (P : (clip G).SimplePath k a b)
    (Q : On G l (outside u) (outside v) (Set.range outside))
    (first : a∈contacts G v) (last : b∈contacts G u)
    (size : k+1+l+1=7) : ContainsExact G 7 := by
  let R := connect (inRim P) Q apart ((attach G _ _).mp last)
  have back := G.symmetric ((attach G _ _).mp first)
  rw [←size]
  exact ⟨R.path.vertex,R.path.injective,G.cycle_embedding_of_closed_path R.path back⟩

private theorem orientation_odd : ∀ a b : Fin 10,a.val%2≠b.val%2 →
    ∃ z : Fin 10,∃ d∈([1,3,5] : List (Fin 10)),
    (a=z∧b=cycleStep z d.val) ∨ (b=z∧a=cycleStep z d.val) := by decide +kernel

private theorem orientation_even : ∀ a b : Fin 10,a≠b → a.val%2=b.val%2 →
    ∃ z : Fin 10,∃ d∈([2,4] : List (Fin 10)),
    (a=z∧b=cycleStep z d.val) ∨ (b=z∧a=cycleStep z d.val) := by decide +kernel

private theorem five_between (G : Graph 13) (cut : ParityCut (clip G))
    (ham : ∀ i,(clip G).Adj i (cycleStep i 1)) (dense : 18≤(clip G).edgeCount)
    {a b : Fin 10} (mixed : a.val%2≠b.val%2) : Nonempty ((clip G).SimplePath 5 a b) := by
  obtain ⟨z,d,hd,turn⟩ := orientation_odd a b mixed
  have ⟨one,three,five⟩ := C7TenRimPorts.five (clip G) cut ham dense z
  have found : Nonempty ((clip G).SimplePath 5 z (cycleStep z d.val)) := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact one
    · exact three
    exact five
  rcases turn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact found
  exact found.elim (fun P=>⟨P.reverse⟩)

private theorem four_between (G : Graph 13) (cut : ParityCut (clip G))
    (ham : ∀ i,(clip G).Adj i (cycleStep i 1)) (dense : 18≤(clip G).edgeCount)
    {a b : Fin 10} (different : a≠b) (same : a.val%2=b.val%2) :
    Nonempty ((clip G).SimplePath 4 a b) := by
  obtain ⟨z,d,hd,turn⟩ := orientation_even a b different same
  have ⟨two,four⟩ := C7TenRimPorts.four (clip G) cut ham dense z
  have found : Nonempty ((clip G).SimplePath 4 z (cycleStep z d.val)) := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
    rcases hd with rfl|rfl
    · exact two
    exact four
  rcases turn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact found
  exact found.elim (fun P=>⟨P.reverse⟩)

private theorem three_between (G : Graph 13) (cut : ParityCut (clip G))
    (ham : ∀ i,(clip G).Adj i (cycleStep i 1)) (dense : 19≤(clip G).edgeCount)
    {a b : Fin 10} (mixed : a.val%2≠b.val%2) : Nonempty ((clip G).SimplePath 3 a b) := by
  obtain ⟨z,d,hd,turn⟩ := orientation_odd a b mixed
  have one := C7TenRimPorts.three_at_19 (clip G) cut ham dense z
  have ⟨three,five⟩ := C7TenRimPorts.three (clip G) cut ham (by omega) z
  have found : Nonempty ((clip G).SimplePath 3 z (cycleStep z d.val)) := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact one
    · exact three
    exact five
  rcases turn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact found
  exact found.elim (fun P=>⟨P.reverse⟩)

variable (G : Graph 13) (cut : ParityCut (clip G)) (ham : ∀ i,(clip G).Adj i (cycleStep i 1))

include cut ham

theorem row_parity (dense : 18≤(clip G).edgeCount) (avoid : ¬ContainsExact G 7)
    {x : Fin 3} {a b : Fin 10} (ha : a∈contacts G x) (hb : b∈contacts G x) : a.val%2=b.val%2 := by
  by_contra bad
  obtain ⟨P⟩ := five_between G cut ham dense bad
  exact avoid (closes P (point G x) ha hb (by decide))

theorem collapse_edge (dense : 18≤(clip G).edgeCount) (avoid : ¬ContainsExact G 7)
    {x y : Fin 3} (xy : G.Adj (outside x) (outside y))
    {a b : Fin 10} (ha : a∈contacts G x) (hb : b∈contacts G y)
    (same : a.val%2=b.val%2) : a=b := by
  by_contra bad
  obtain ⟨P⟩ := four_between G cut ham dense bad same
  let Q := extend (point G y) (fun _ eq=>G.loopless _ (eq ▸ G.symmetric xy)) (G.symmetric xy)
  exact avoid (closes P Q ha hb (by decide))

theorem parity_along_two (dense : 19≤(clip G).edgeCount) (avoid : ¬ContainsExact G 7)
    {x y z : Fin 3} (xz : x≠z)
    (xy : G.Adj (outside x) (outside y)) (yz : G.Adj (outside y) (outside z))
    {a b : Fin 10} (ha : a∈contacts G x) (hb : b∈contacts G z) : a.val%2=b.val%2 := by
  by_contra bad
  obtain ⟨P⟩ := three_between G cut ham dense bad
  let first := extend (point G z) (fun _ eq=>G.loopless _ (eq ▸ G.symmetric yz)) (G.symmetric yz)
  have new (i : Fin 2) : first.path.vertex i≠outside x := by
    induction i using Fin.lastCases with
    | last => rw [first.path.last]; exact fun eq=>G.loopless _ (eq ▸ G.symmetric xy)
    | cast i =>
      have same : first.path.vertex i.castSucc=outside z := by
        simp [first,extend,point,Graph.SimplePath.snoc,Graph.SimplePath.single]
      rw [same]
      exact fun eq=>xz (outside_injective eq.symm)
  let Q := extend first new (G.symmetric xy)
  exact avoid (closes P Q ha hb (by decide))

#print axioms row_parity
#print axioms collapse_edge
#print axioms parity_along_two
end Erdos556External.C7TenRimSplices
