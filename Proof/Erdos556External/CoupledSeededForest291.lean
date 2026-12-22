module
import all Erdos556External.EvenPacketPrefix291
import all Erdos556External.SeededForestCycle

/-! Private R70 exact seeded forest consumer, Christian Hissibini.
Source r85: recruit actual even prefixes, compatible singletons and
distinct seam witnesses. Six/eight-edge packets share this geometric
consumer; the upstream seeds, packets and full-class stocks remain
explicit here and must be recruited by the actual-colouring root. -/
namespace Erdos556External.CoupledSeededForest291
open Erdos556 Erdos556Splices DisjointEvenPaths291 EvenPrefixForest
set_option autoImplicit false

theorem close {N m g w h H defect : Nat} (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (part : Fin N → Bool) (red green : Fin 3) (preferred : Fin 3 → Bool)
    (stock : List (Fin N)) (stockDistinct : stock.Nodup)
    (seed : NormalizedOddSeed.Data colour c (fun x => decide (x∈stock)) true)
    (packets : List (Packet H colour part red green preferred))
    (same : ∀ p∈packets,p.shade=c)
    (pathsDistinct : (packets.map Packet.vertices).flatten.Nodup)
    (fresh : ∀ x∈seed.vertices,x∉(packets.map Packet.vertices).flatten)
    (halfChoice : H=3 ∨ H=4) (enoughPaths : h≤H*packets.length)
    (compatible : ∀ p∈packets,∀ x∈p.vertices,x∈stock ↔ part x=preferred c)
    (componentsRoom : (h+H-1)/H+1≤w) (stockRoom : h+w+1≤stock.length)
    (W : Fin g → Fin N) (wi : Function.Injective W)
    (outside : ∀ j x,x∈seed.vertices++(packets.map Packet.vertices).flatten++stock → W j≠x)
    (defects : ∀ x∈stock,(FanPathReturns.missing colour c W x).length≤defect)
    (witnessRoom : w+2*defect≤g)
    (length : seed.edges+2*h+2*w=2*m+1) (three : 3≤2*m+1) :
    MonochromaticCycle (2*m+1) colour := by
  classical
  obtain ⟨pieces,pieceCount,pieceSize,pieceSub,pieceGood,pieceCompatible⟩ :=
    EvenPacketPrefix291.truncate packets c same halfChoice h enoughPaths
  have membership : ∀ x∈(packets.map Packet.vertices).flatten,x∈stock ↔ part x=preferred c := by
    intro x hx
    obtain ⟨vs,hvs,hx⟩ := List.mem_flatten.mp hx
    obtain ⟨p,hp,equal⟩ := List.mem_map.mp hvs
    exact compatible p hp x (by simpa only [equal] using hx)
  have newCount : (pieces.flatten.filter (fun x => decide ((decide (x∈stock))=true))).length=h+pieces.length := by
    have equal : pieces.flatten.filter (fun x => decide ((decide (x∈stock))=true))=
        pieces.flatten.filter (fun x => decide (part x=preferred c)) := by
      apply List.filter_congr
      intro x hx
      simp only [decide_eq_true_eq,membership x (pieceSub.subset hx)]
    rw [equal]
    exact pieceCompatible
  let components := seed.vertices::pieces
  have compCount : components.length=pieces.length+1 := rfl
  have compSize : components.flatten.length=seed.edges+1+2*h+pieces.length := by
    simp only [components,List.flatten_cons,List.length_append,seed.size]
    omega
  have compDistinct : components.flatten.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨seed.simple.1,pieceSub.nodup pathsDistinct,?_⟩
    intro x hx y hy equal
    exact fresh x hx (equal.symm ▸ pieceSub.subset hy)
  have compGood : ∀ p∈components,p≠[] ∧ Chain (fun x y => colour x y=c) p ∧
      EndpointPart (fun x => decide (x∈stock)) true p := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl|later
    · have size := seed.size
      have odd := seed.odd
      exact ⟨by intro empty;simp only [empty,List.length_nil] at size;rcases odd with one|three <;> omega,
        seed.simple.2,seed.endpoints⟩
    · refine ⟨(pieceGood p later).1,(pieceGood p later).2.1,?_⟩
      intro x endpoint
      have oldPart := (pieceGood p later).2.2 x endpoint
      have inComponent : x∈p := by
        rcases endpoint with first|last
        · exact List.mem_of_head? first
        · exact List.mem_of_getLast? last
      have actual : x∈(packets.map Packet.vertices).flatten :=
        pieceSub.subset (List.mem_flatten.mpr ⟨p,later,inComponent⟩)
      exact of_decide_eq_true (by simpa only [decide_eq_true_eq] using (membership x actual).mpr oldPart)
  have compSpent : (components.flatten.filter (fun x => decide ((decide (x∈stock))=true))).length=h+pieces.length+2 := by
    simp only [components,List.flatten_cons,List.filter_append,List.length_append,seed.compatibleCount]
    omega
  have room : components.length≤w := by omega
  have freshBudget : (h+pieces.length+2)+(w-components.length)≤stock.length := by omega
  obtain ⟨forest,forestCount,forestDistinct,forestSize,forestGood,forestInside⟩ :=
    ForestSingletonCompletion.complete colour c (fun x => decide (x∈stock)) true stock stockDistinct
      (fun x hx => by simpa using hx) components
      compDistinct compGood room (Nat.le_of_eq compSpent) freshBudget
  have originalSubset : components.flatten⊆seed.vertices++(packets.map Packet.vertices).flatten := by
    intro x hx
    rcases List.mem_append.mp hx with inSeed|inPiece
    · exact List.mem_append_left _ inSeed
    · exact List.mem_append_right _ (pieceSub.subset inPiece)
  have allInside : forest.flatten⊆seed.vertices++(packets.map Packet.vertices).flatten++stock := by
    intro x hx
    rcases List.mem_append.mp (forestInside hx) with previous|inStock
    · exact List.mem_append_left _ (originalSubset previous)
    · exact List.mem_append_right _ inStock
  have endDefects : ∀ p∈forest,∀ x,p.head?=some x ∨ p.getLast?=some x →
      (FanPathReturns.missing colour c W x).length≤defect := by
    intro p hp x endpoint
    have compatible := (forestGood p hp).2.2 x endpoint
    exact defects x (of_decide_eq_true compatible)
  apply CompatibleForestCycle.cycle_from_list colour symmetric c forest (by omega)
    (fun p hp => (forestGood p hp).2.1) (fun p hp => (forestGood p hp).1) forestDistinct W wi
    (fun j x hx => outside j x (allInside hx)) endDefects (by omega) _ three
  omega

#print axioms Erdos556External.CoupledSeededForest291.close
end Erdos556External.CoupledSeededForest291
