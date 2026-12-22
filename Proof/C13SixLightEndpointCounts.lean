module
import all C13SixMarkedEndpointCounts

/-! Christian Hissibini, private. A dense light side forces the actual
cut to meet its degree core and produces charged light endpoints. -/
namespace Erdos556External.C13SixLightEndpointCounts

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixLongBudget C13CliqueSixOffRows C13SixChordRowLimits C13SixReturnCredit
open C13SixLightCoreReturns C13SixThirtyFastArithmetic
open C13CliqueTenRowLedger (row)
open C13PartitionEdgeLedger (directed)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

private theorem recruit_sharp (G : Graph n) (L : Finset (Fin n)) (d : Nat) :
    ∃ D : Core G L d,d≤L.card→D.vertices=∅→
      G.edgeCountIn L.toList≤(RamseyC9.edgePairs d).length+(d-1)*(L.card-d) := by
  classical
  refine Finset.strongInductionOn (p:=fun L=>∃ D : Core G L d,d≤L.card→D.vertices=∅→
     G.edgeCountIn L.toList≤(RamseyC9.edgePairs d).length+(d-1)*(L.card-d)) L ?_
  intro S ih
  by_cases small : S.card≤d
  · obtain ⟨D⟩ := recruit G S d
    refine ⟨D,fun lower _=>?_⟩
    have eq : S.card=d := by omega
    have b := C13CliqueNineShortBudget.edges_cap G S
    rw [eq] at b
    omega
  by_cases vertex : ∃ x∈S,(row G S x).card<d
  · obtain ⟨x,hx,degree⟩ := vertex
    let T := S.erase x
    have sub : T⊆S := Finset.erase_subset _ _
    obtain ⟨D,sharper⟩ := ih T (Finset.erase_ssubset hx)
    have split := (lowerDelete%) G S hx
    change G.edgeCountIn S.toList=G.edgeCountIn T.toList+(row G S x).card at split
    have card := Finset.card_erase_add_one hx
    have fit := Finset.card_le_card D.sub
    have diff : S.card-D.vertices.card=T.card-D.vertices.card+1 := by change T.card+1=S.card at card;omega
    have step : S.card-d=T.card-d+1 := by change T.card+1=S.card at card;omega
    have debit := D.paid
    let E : Core G S d := ⟨D.vertices,D.sub.trans sub,D.minDegree,by
      change G.edgeCountIn S.toList≤G.edgeCountIn D.vertices.toList+(d-1)*(S.card-D.vertices.card)
      change G.edgeCountIn T.toList≤G.edgeCountIn D.vertices.toList+(d-1)*(T.card-D.vertices.card) at debit
      rw [diff,Nat.mul_add,Nat.mul_one]
      omega⟩
    refine ⟨E,fun _ empty=>?_⟩
    change D.vertices=∅ at empty
    have bound := sharper (by change T.card+1=S.card at card;omega) empty
    rw [step,Nat.mul_add,Nat.mul_one]
    omega
  push Not at vertex
  let E : Core G S d := ⟨S,Finset.Subset.refl _,vertex,by simp⟩
  refine ⟨E,fun _ empty=>?_⟩
  change S=∅ at empty
  rw [empty,Finset.card_empty] at small
  omega

def slotLoss (d : Nat) (t : Fin 6) : Nat := C13SixSmallMarks.slotLoss d t

def edgeBill (l d s : Nat) : Nat := fastCap s+(d-1)*(l-s)

def emptyBill (l d : Nat) : Nat := (RamseyC9.edgePairs d).length+(d-1)*(l-d)

theorem paid (M : Shortest G f 6) (long : 11≤M.length) (brief : M.length≤12)
    (W : Finset (Fin n)) (size : W.card≤31) (out : ∀ x∈W,x∉Set.range f)
    (off : ∀ x∈W,x∉Set.range M.route.path.vertex) (avoid : ¬G.ContainsCycle 13)
    (t : Fin 6) (shape : t=0 ∨ ∃ a c : Fin 5,a.val+c.val+1=t.val ∧ C13CliqueSixChordBudget.touch M long a c)
    (d : Nat) (big : 3≤d) :
    let H := marked G f W
    let L := W\H
    let e := G.edgeCountIn L.toList
    let cut := directed G H L
    d≤L.card→emptyBill L.card d<e→
    (∀ s : Nat,d+1≤s→s≤L.card→e≤edgeBill L.card d s→H.card*(L.card-s)<cut) →
    slotLoss d t≤credit M L := by
  classical
  intro H L e cut fit many mustJoin
  have room : L.card≤31 := (Finset.card_le_card (Finset.sdiff_subset : L⊆W)).trans size
  obtain ⟨D,sharp⟩ := recruit_sharp G L d
  obtain ⟨bill,sizes⟩ := outer_bound D room avoid
  rcases sizes with zero|stock
  · have empty := Finset.card_eq_zero.mp zero
    have impossible := sharp fit empty
    change e≤emptyBill L.card d at impossible
    omega
  have available := Finset.card_le_card D.sub
  have fix := fastCap_exact ⟨D.vertices.card,by omega⟩
  change C13CliqueSixRemainder.cap D.vertices.card=fastCap D.vertices.card at fix
  change G.edgeCountIn L.toList≤C13CliqueSixRemainder.cap D.vertices.card+(d-1)*(L.card-D.vertices.card) at bill
  rw [fix] at bill
  have attached := mustJoin D.vertices.card stock available bill
  have bound (k : Fin 5) (low : 2≤k.val) : (d-(k.val-2))*(3-contactCap t.val k.val)≤credit M L := by
    obtain ⟨A,sub,count,paths⟩ := endpoints M W D attached k low (by have := k.isLt;omega)
    have rows (x : Fin n) (hx : x∈A) : (slots M x).card≤contactCap t.val k.val := by
      obtain ⟨y,yH,⟨Q⟩⟩ := paths x hx
      exact rowBound M long brief out off t shape k yH Q
    have pay := at_least M sub rows
    have mul := Nat.mul_le_mul_right (3-contactCap t.val k.val) count
    rw [Nat.mul_comm A.card] at mul
    exact mul.trans pay
  have two := bound 2 (by decide)
  have three := bound 3 (by decide)
  have four := bound 4 (by decide)
  unfold slotLoss C13SixSmallMarks.slotLoss
  exact max_le (by simpa using two) (max_le three four)

#print axioms paid
end Erdos556External.C13SixLightEndpointCounts

