module
public meta import Lean.PrivateName
import all C8ExteriorProfile

/-! Christian Hissibini, private. Few missing edges are inherited by
induced lists and force short paths in their larger subsets. -/
namespace Erdos556External.C8NearCompleteExterior
open RamseyC9 ExteriorBlockReduction C8PentagonPathRestriction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

def pairs : Nat → Nat
  | 0 => 0
  | k+1 => pairs k+k

theorem edge_cap {n : Nat} (G : Graph n) (xs : List (Fin n)) :
    G.edgeCountIn xs≤pairs xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x rest ih =>
    change G.degreeIn rest x+G.edgeCountIn rest≤pairs rest.length+rest.length
    have low : G.degreeIn rest x≤rest.length := by
      classical
      unfold Graph.degreeIn
      exact List.countP_le_length
    omega

noncomputable def deficit {n : Nat} (G : Graph n) (xs : List (Fin n)) : Nat :=
  pairs xs.length-G.edgeCountIn xs

private theorem erased {n : Nat} (G : Graph n) (xs : List (Fin n)) {x : Fin n} (mem : x∈xs) :
    deficit G (xs.erase x)≤deficit G xs := by
  have edge := G.edgeCountIn_erase mem
  have degree := G.degreeIn_le_pred_length mem
  have length := List.length_erase_of_mem mem
  have nonzero : 0<xs.length := List.length_pos_iff.mpr (by intro e;simp [e] at mem)
  have step : xs.length=(xs.erase x).length+1 := by omega
  have pairStep : pairs xs.length=pairs (xs.erase x).length+(xs.erase x).length := by
    rw [step,pairs]
  unfold deficit
  omega

theorem deficit_subset {n : Nat} (G : Graph n) (xs ys : List (Fin n))
    (ndX : xs.Nodup) (ndY : ys.Nodup) (sub : xs⊆ys) :
    deficit G xs≤deficit G ys := by
  classical
  suffices ∀ k,∀ host : List (Fin n),host.length=k → host.Nodup → xs⊆host →
      deficit G xs≤deficit G host by
    exact this ys.length ys rfl ndY sub
  intro k
  induction k using Nat.strongRecOn with
  | ind k smaller =>
    intro host size nodup subset
    by_cases reverse : host⊆xs
    · have perm := (List.perm_ext_iff_of_nodup ndX nodup).mpr (fun _=>⟨fun h=>subset h,fun h=>reverse h⟩)
      unfold deficit
      rw [perm.length_eq,G.edgeCountIn_perm perm]
    · have extra : ∃ x∈host,x∉xs := by
        by_contra no
        apply reverse
        intro x xh
        by_contra absent
        exact no ⟨x,xh,absent⟩
      obtain ⟨x,xh,xOut⟩ := extra
      have short : (host.erase x).length<k := by
        rw [List.length_erase_of_mem xh,← size]
        have pos : 0<host.length := List.length_pos_iff.mpr (by intro e;simp [e] at xh)
        omega
      have use := smaller (host.erase x).length short _ rfl (nodup.erase x) (by
        intro y yh
        have diff : y≠x := fun e=>xOut (e ▸ yh)
        exact (List.mem_erase_of_ne diff).mpr (subset yh))
      exact use.trans (erased G host xh)

private theorem degree_from_deficit {n : Nat} (G : Graph n) (xs : List (Fin n))
    {x : Fin n} (mem : x∈xs) : xs.length-1≤deficit G xs+G.degreeIn xs x := by
  have step : xs.length=(xs.erase x).length+1 := by
    have length := List.length_erase_of_mem mem
    have nonzero : 0<xs.length := List.length_pos_iff.mpr (by intro e;simp [e] at mem)
    omega
  have pairStep : pairs xs.length=pairs (xs.erase x).length+(xs.erase x).length := by
    rw [step,pairs]
  have loss := G.edgeCountIn_erase mem
  have cap := edge_cap G (xs.erase x)
  unfold deficit
  omega

macro "nearCompletePick%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8PentagonExteriorBounds h.getId))

private def pathTwo {n : Nat} (G : Graph n) (a b c : Fin n) (nd : [a,b,c].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) : G.SimplePath 2 a c := by
  refine ⟨fun i=>[a,b,c][i.val],?_,rfl,rfl,?_⟩
  · intro i j eq
    exact Fin.ext (nd.eq_of_getElem_eq i.isLt j.isLt eq)
  intro i
  have split : ∀ j : Fin 2,j=0 ∨ j=1 := by decide
  rcases split i with rfl|rfl
  · exact ab
  exact bc

private theorem unequal {n : Nat} {G : Graph n} {a b : Fin n} (edge : G.Adj a b) : a≠b :=
  fun h=>G.loopless b (h ▸ edge)

theorem path2 {n : Nat} (G : Graph n) (xs : List (Fin n)) (nd : xs.Nodup)
    (many : 5≤xs.length) (lost : deficit G xs≤2) :
    ∃ a b,∃ P : G.SimplePath 2 a b,∀ i,P.vertex i∈xs := by
  obtain ⟨v,mem⟩ : ∃ v,v∈xs := by
    cases xs with
    | nil => simp at many
    | cons v rest => exact ⟨v,by simp⟩
  have floor := degree_from_deficit G xs mem
  obtain ⟨a,aMem,va,_⟩ := (nearCompletePick% Erdos556External.C8PentagonExteriorBounds.pick)
    G xs [] nd v (by simp only [List.length_nil];omega)
  obtain ⟨b,bMem,vb,ba⟩ := (nearCompletePick% Erdos556External.C8PentagonExteriorBounds.pick)
    G xs [a] nd v (by simp only [List.length_cons,List.length_nil];omega)
  have ba' : b≠a := by simpa using ba
  have once : [a,v,b].Nodup := by simp [(unequal va).symm,ba'.symm,unequal vb]
  let P := pathTwo G a v b once (G.symmetric va) vb
  refine ⟨a,b,P,?_⟩
  intro i
  change [a,v,b][i.val]∈xs
  have h : [a,v,b]⊆xs := by
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl <;> assumption
  exact h (List.getElem_mem i.isLt)

theorem path3 {n : Nat} (G : Graph n) (xs : List (Fin n)) (nd : xs.Nodup)
    (many : 6≤xs.length) (size : xs.length≤9) (lost : deficit G xs≤3) :
    ∃ a b,∃ P : G.SimplePath 3 a b,∀ i,P.vertex i∈xs := by
  classical
  have minTwo (v : Fin n) (mem : v∈xs) : 2≤G.degreeIn xs v := by
    have use := degree_from_deficit G xs mem
    omega
  have needs : xs.length+3<pairs xs.length := by
    have cases : ∀ k : Fin 10,6≤k.val → k.val+3<pairs k.val := by decide +kernel
    exact cases ⟨xs.length,by omega⟩ many
  obtain ⟨v,mem,high⟩ : ∃ v∈xs,3≤G.degreeIn xs v := by
    by_contra none
    have every (x : Fin n) (h : x∈xs) : G.degreeIn xs x≤2 := by
      by_contra high
      exact none ⟨x,h,by omega⟩
    have total := CutEdgeBudget.row_sum_le xs (G.degreeIn xs) 2 every
    have edges := G.degree_sum xs
    unfold deficit at lost
    omega
  obtain ⟨c,cMem,vc,_⟩ := (nearCompletePick% Erdos556External.C8PentagonExteriorBounds.pick)
    G xs [] nd v (by simp only [List.length_nil];omega)
  obtain ⟨d,dMem,cd,dv⟩ := (nearCompletePick% Erdos556External.C8PentagonExteriorBounds.pick)
    G xs [v] nd c (by have h:=minTwo c cMem;simp only [List.length_cons,List.length_nil];omega)
  obtain ⟨a,aMem,va,aOut⟩ := (nearCompletePick% Erdos556External.C8PentagonExteriorBounds.pick)
    G xs [c,d] nd v (by simp only [List.length_cons,List.length_nil];omega)
  have dv' : d≠v := by simpa using dv
  have aChecks : a≠c ∧ a≠d := by simpa using aOut
  have once : [a,v,c,d].Nodup := by simp [(unequal va).symm,aChecks.1,aChecks.2,
    unequal vc,dv'.symm,unequal cd]
  let P := pathThree G a v c d once (G.symmetric va) vc cd
  refine ⟨a,d,P,?_⟩
  intro i
  change [a,v,c,d][i.val]∈xs
  have h : [a,v,c,d]⊆xs := by
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> assumption
  exact h (List.getElem_mem i.isLt)

#print axioms path2
#print axioms path3
end Erdos556External.C8NearCompleteExterior
