module
import all C13SmallCliquePathContacts

/-! Christian Hissibini, private. An eleven-edge return cannot share a
clique anchor at its ends. The two end rows then bound the inner rows
at every shorter-return distance. -/
namespace Erdos556External.C13SmallCliqueShortContactCap

open RamseyC12 C12CliqueExteriorPaths C13PathsOnDisjointSets
open C13SmallCliqueMarkedBlocks (clique threshold base)
open C13ColourSmallCliqueReturns (Triangular)
open C13CliqueNineShortBudget (cliqueSet)
open C13CliqueTenRowLedger (row directed_rows by_image)
open C13PartitionEdgeLedger (directed)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n : Nat} {G : Graph n}

private theorem endDisjoint (T : Triangular G) (short : T.route.length=11) (avoid : ¬G.ContainsCycle 13) :
    Disjoint (attachments G T.vertices T.route.route.x) (attachments G T.vertices T.route.route.y) := by
  apply Finset.disjoint_left.mpr
  intro c hcX hcY
  let P := T.route.route.path
  let A : On (relation G) T.route.length T.route.route.x T.route.route.y (Set.range P.vertex) :=
    ⟨P,fun i=>⟨i,rfl⟩⟩
  let B : On (relation G) 0 (T.vertices c) (T.vertices c) {T.vertices c} :=
    ⟨RamseyC9.Graph.SimplePath.single (relation G) _,fun _=>rfl⟩
  have sep : Disjoint (Set.range P.vertex) ({T.vertices c} : Set (Fin n)) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨i,rfl⟩ hit
    exact T.route.route.exterior i ⟨c,hit.symm⟩
  let C := connect A B sep (attached hcY)
  have edge : G.adj (T.vertices c) T.route.route.x=true := (G.symm _ _).trans (attached hcX)
  have cycle := closes G C edge
  have length : T.route.length+1+0+1=13 := by omega
  exact avoid (length ▸ cycle)

private theorem rowBound {m : Nat} (A B : Finset (Fin m)) (pos : 0 < B.card)
    (same : ∀ x∈A,∀ y∈B,x=y) : A.card ≤ if 2 ≤ B.card then 0 else 1 := by
  by_cases empty : A=∅
  · simp [empty]
  obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨y,hy⟩ := Finset.card_pos.mp pos
  have aOne : A.card ≤ 1 :=
    Finset.card_le_one.mpr (fun _ he _ hf=>(same _ he y hy).trans (same _ hf y hy).symm)
  have bOne : B.card ≤ 1 :=
    Finset.card_le_one.mpr (fun _ he _ hf=>(same x hx _ he).symm.trans (same x hx _ hf))
  rwa [if_neg (by omega)]

private def cost (a : Fin 3) (s t : Nat) (i : Fin 12) : Nat :=
  if i.val=0 then s else if i.val=11 then t else
  if i.val ≤ 11-threshold a then (if 2 ≤ t then 0 else 1) else
  if threshold a ≤ i.val then (if 2 ≤ s then 0 else 1) else clique a-1

def shortCap (a : Fin 3) : Nat := if a=1 then 20 else 18

def cap (a : Fin 3) (p : Nat) : Nat :=
  if p=11 then shortCap a else (clique a-1)*(p+1-C13SmallCliquePathContacts.pairs a p)

private theorem table : ∀ a : Fin 3,∀ s t : Fin 5,1 ≤ s.val→1 ≤ t.val→s.val+t.val ≤ clique a→
    (∑ i : Fin 12,cost a s.val t.val i) ≤ shortCap a := by decide +kernel

theorem paid (T : Triangular G) (avoid : ¬G.ContainsCycle 13) :
    directed G (C13SmallCliqueChordCap.pathSet T) (cliqueSet T.vertices) ≤ cap T.a T.route.length := by
  classical
  by_cases short : T.route.length=11
  · rw [cap,if_pos short]
    let P := T.route.route.path
    let A := attachments G T.vertices T.route.route.x
    let B := attachments G T.vertices T.route.route.y
    let V : Fin (T.route.length+1) ↪ Fin n := ⟨P.vertex,P.injective⟩
    have eq : 12=T.route.length+1 := by omega
    let e : Fin 12 ≃ Fin (T.route.length+1) := finCongr eq
    have val (i : Fin 12) : (e i).val=i.val := rfl
    have initial : P.vertex (e 0)=T.route.route.x := P.first
    have final : P.vertex (e 11)=T.route.route.y := by
      have last : e 11=Fin.last T.route.length := Fin.ext (by rw [val];change 11=T.route.length;omega)
      rw [last,P.last]
    have ap : 1 ≤ A.card := Finset.card_pos.mpr
      ⟨T.route.route.a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,T.route.route.first⟩⟩
    have bp : 1 ≤ B.card := Finset.card_pos.mpr
      ⟨T.route.route.b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,T.route.route.last⟩⟩
    have sum : A.card+B.card ≤ clique T.a := by
      rw [←Finset.card_union_of_disjoint (endDisjoint T short avoid)]
      simpa using Finset.card_le_univ (A∪B)
    have rowCap (i : Fin 12) :
        (attachments G T.vertices (P.vertex (e i))).card ≤ cost T.a A.card B.card i := by
      have top := i.isLt
      unfold cost
      by_cases zero : i.val=0
      · rw [if_pos zero,show i=0 from Fin.ext zero,initial]
      rw [if_neg zero]
      by_cases last : i.val=11
      · rw [if_pos last,show i=11 from Fin.ext last,final]
      rw [if_neg last]
      by_cases early : i.val ≤ 11-threshold T.a
      · rw [if_pos early]
        apply rowBound _ B bp
        intro u hu v hv
        apply C13SmallCliquePathContacts.sameAnchor T (i:=e i) (j:=e 11)
        · rw [val,val]
          change threshold T.a ≤ 11-i.val
          omega
        · rw [val,val]
          change 11-i.val < T.route.length
          omega
        · exact hu
        change v∈attachments G T.vertices (P.vertex (e 11))
        rw [final]
        exact hv
      rw [if_neg early]
      by_cases late : threshold T.a ≤ i.val
      · rw [if_pos late]
        apply rowBound _ A ap
        intro u hu v hv
        symm
        apply C13SmallCliquePathContacts.sameAnchor T (i:=e 0) (j:=e i)
        · rw [val,val]
          change threshold T.a ≤ i.val-0
          omega
        · rw [val,val]
          change i.val-0 < T.route.length
          omega
        · change v∈attachments G T.vertices (P.vertex (e 0))
          rw [initial]
          exact hv
        exact hu
      rw [if_neg late]
      exact (earOld% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
        G T.vertices T.complete T.maximal (T.route.route.exterior (e i))
    have path : C13SmallCliqueChordCap.pathSet T=Finset.univ.map (e.toEmbedding.trans V) := by
      change Finset.univ.map V=Finset.univ.map (e.toEmbedding.trans V)
      ext z
      constructor
      · intro h
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
        exact Finset.mem_map.mpr ⟨e.symm i,Finset.mem_univ _,congrArg V (e.apply_symm_apply i)⟩
      intro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_map.mpr ⟨e i,Finset.mem_univ _,rfl⟩
    have hSize : clique T.a ≤ 5 := by unfold clique;have := T.a.isLt;omega
    rw [path,directed_rows,Finset.sum_map]
    have rows (i : Fin 12) : (row G (cliqueSet T.vertices) ((e.toEmbedding.trans V) i)).card=
        (attachments G T.vertices (P.vertex (e i))).card := by
      change (row G (Finset.univ.map T.vertices) (P.vertex (e i))).card=_
      rw [by_image]
      rfl
    simp only [rows]
    exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>rowCap i)).trans
      (table T.a ⟨A.card,by omega⟩ ⟨B.card,by omega⟩ ap bp sum)
  rw [cap,if_neg short]
  exact C13SmallCliquePathContacts.paid T

#print axioms paid
end Erdos556External.C13SmallCliqueShortContactCap
