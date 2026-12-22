module
import all Erdos556External.NucleusTypedReserve

/-! Private #556, Christian Hissibini. r85 BLOC1, nucleus return:
actual green witness-to-witness paths, supported on the real nucleus plus
their two ends. Needed by the two-type anchor restrictions; not a separate
scientific progress unit. Recruitment of the nucleus is not an input here.
-/
namespace Erdos556External.NucleusWitnessPaths
open RamseyC9 CompleteCutPaths NucleusWitnessTypes
set_option autoImplicit false

private theorem snoc_members {N d : Nat} {G : Graph N} {a b : Fin N}
    (path : G.SimplePath d a b) (v : Fin N) (fresh : ∀ i,path.vertex i≠v)
    (edge : G.Adj b v) (i : Fin (d+2)) :
    (path.snoc v fresh edge).vertex i=v ∨
      ∃ j,(path.snoc v fresh edge).vertex i=path.vertex j := by
  induction i using Fin.lastCases with
  | last => exact Or.inl (path.snoc v fresh edge).last
  | cast i =>
    apply Or.inr
    refine ⟨i,?_⟩
    change Fin.lastCases v path.vertex i.castSucc=path.vertex i
    exact Fin.lastCases_castSucc i

private theorem attach_ends {N d : Nat} (G : Graph N) {a b : Fin N}
    (path : G.SimplePath d a b) (support : Fin N → Prop)
    (inside : ∀ i,support (path.vertex i))
    (x y : Fin N) (different : x≠y) (awayX : ¬support x) (awayY : ¬support y)
    (first : G.Adj x a) (last : G.Adj y b) :
    ∃ full : G.SimplePath (d+2) x y,
      ∀ i,full.vertex i=x ∨ full.vertex i=y ∨ support (full.vertex i) := by
  have freshX : ∀ i,path.reverse.vertex i≠x := by
    intro i same
    exact awayX (same ▸ inside i.rev)
  let left := path.reverse.snoc x freshX (G.symmetric first)
  have leftSupport (i) : left.vertex i=x ∨ support (left.vertex i) := by
    rcases snoc_members path.reverse x freshX (G.symmetric first) i with atX | ⟨j,atPath⟩
    · exact Or.inl atX
    · exact Or.inr (atPath ▸ inside j.rev)
  have freshY : ∀ i,left.reverse.vertex i≠y := by
    intro i same
    rcases leftSupport i.rev with atX | within
    · exact different (atX.symm.trans same)
    · exact awayY (same ▸ within)
  let full := left.reverse.snoc y freshY (G.symmetric last)
  refine ⟨full,?_⟩
  intro i
  rcases snoc_members left.reverse y freshY (G.symmetric last) i with atY | ⟨j,atLeft⟩
  · exact Or.inr (Or.inl atY)
  · rcases leftSupport j.rev with atX | within
    · exact Or.inl (atLeft.trans atX)
    · exact Or.inr (Or.inr (atLeft ▸ within))

theorem same_other_clique {N m : Nat} (four : 4≤m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (green : Fin 3) (P Q : Fin m → Fin N)
    (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j) (cut : ∀ i j,colour (P i) (Q j)=green)
    (x y : Fin N) (different : x≠y)
    (awayX : ¬InCut P Q x) (awayY : ¬InCut P Q y)
    (pickX pickY : Fin (m-2) → Fin m)
    (yDistinct : Function.Injective pickY)
    (xGreen : ∀ i,colour x (Q (pickX i))=green)
    (yGreen : ∀ i,colour y (Q (pickY i))=green) :
    ∃ path : (colourGraph colour symmetric green).SimplePath (2*m-2) x y,
      ∀ i,path.vertex i=x ∨ path.vertex i=y ∨ InCut P Q (path.vertex i) := by
  let z : Fin (m-2) := ⟨0,by omega⟩
  let o : Fin (m-2) := ⟨1,by omega⟩
  have differentIndices : z≠o := by intro same;have := congrArg Fin.val same;change 0=1 at this;omega
  have endChoice : ∃ j : Fin (m-2),pickX z≠pickY j := by
    by_cases same : pickX z=pickY z
    · exact ⟨o,fun last => differentIndices (yDistinct (same.symm.trans last))⟩
    · exact ⟨z,same⟩
  obtain ⟨j,ends⟩ := endChoice
  let G := colourGraph colour symmetric green
  obtain ⟨inner,inside⟩ := NucleusCutPaths.same_side (d:=m-2) G (by omega) (by omega) (by omega)
    Q P qDistinct pDistinct (fun i j => Ne.symm (apart j i))
    (fun i j => G.symmetric ⟨apart j i,cut j i⟩) (pickX z) (pickY j) ends
  have insideOriginal : ∀ i,InCut P Q (inner.vertex i) := fun i => (inside i).symm
  have first : G.Adj x (Q (pickX z)) :=
    ⟨fun same => awayX (Or.inr ⟨pickX z,same⟩),xGreen z⟩
  have last : G.Adj y (Q (pickY j)) :=
    ⟨fun same => awayY (Or.inr ⟨pickY j,same⟩),yGreen j⟩
  have result := attach_ends G inner (InCut P Q) insideOriginal x y different awayX awayY first last
  have length : 2*(m-2)+2=2*m-2 := by omega
  rw [length] at result
  exact result

theorem opposite_other_cliques {N m : Nat} (three : 3≤m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (green : Fin 3) (P Q : Fin m → Fin N)
    (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j) (cut : ∀ i j,colour (P i) (Q j)=green)
    (x y : Fin N) (different : x≠y)
    (awayX : ¬InCut P Q x) (awayY : ¬InCut P Q y)
    (p q : Fin m) (first : colour x (P p)=green) (last : colour y (Q q)=green) :
    ∃ path : (colourGraph colour symmetric green).SimplePath (2*m-1) x y,
      ∀ i,path.vertex i=x ∨ path.vertex i=y ∨ InCut P Q (path.vertex i) := by
  let G := colourGraph colour symmetric green
  obtain ⟨inner,inside⟩ := NucleusCutPaths.opposite_sides (d:=m-2) G (by omega) (by omega) (by omega)
    P Q pDistinct qDistinct apart (fun i j => ⟨apart i j,cut i j⟩) p q
  have start : G.Adj x (P p) := ⟨fun same => awayX (Or.inl ⟨p,same⟩),first⟩
  have finish : G.Adj y (Q q) := ⟨fun same => awayY (Or.inr ⟨q,same⟩),last⟩
  have result := attach_ends G inner (InCut P Q) inside x y different awayX awayY start finish
  have length : 2*(m-2)+1+2=2*m-1 := by omega
  rw [length] at result
  exact result

#check same_other_clique
#check opposite_other_cliques
end Erdos556External.NucleusWitnessPaths
