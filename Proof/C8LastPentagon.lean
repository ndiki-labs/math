module
public meta import Lean.PrivateName
import all C8PentagonExteriorBounds

/-! Christian Hissibini, private. Close the final triangle-free branch
using the exterior degree and path restrictions of a lone pentagon. -/
namespace Erdos556External.C8LastPentagon
open Erdos556 RamseyC9 ExteriorBlockReduction C8PentagonPair C8PentagonPacking
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

macro "lastPentagonPackFact%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8PentagonPacking h.getId))

private theorem payment {n : Nat} (G : Graph n) (P : Pentagon G) (nt : ¬ContainsExact G 3)
    (xs : List (Fin n)) :
    (xs.map (G.degreeIn P.list)).sum ≤
      xs.length+(xs.filter (fun x=>decide (G.degreeIn P.list x=2))).length := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    have one := contacts G P nt a
    by_cases full : G.degreeIn P.list a=2
    · simp [full] <;> omega
    simp only [List.map_cons,List.sum_cons,List.length_cons,List.filter_cons,
      decide_eq_false_iff_not.mpr full,Bool.false_eq_true,ite_false]
    omega

private theorem exteriorCap {n : Nat} (G : Graph n) (P : Pentagon G)
    (maximal : MaximalPack G 1) (nt : ¬ContainsExact G 3) (ne : ¬ContainsExact G 8)
    (xs : List (Fin n)) (small : xs.length≤24) (nd : xs.Nodup)
    (away : ∀ x∈xs,x∉P.list) :
    G.edgeCountIn xs≤C8BipartiteCaps.cap xs.length := by
  let label (i : Fin xs.length) : Fin n := xs[i.val]
  let H := G.induced label
  have once : Function.Injective label :=
    fun i j e=>Fin.ext (nd.eq_of_getElem_eq i.isLt j.isLt e)
  have indexed : (List.finRange xs.length).map label=xs := by
    apply List.ext_getElem
    · simp
    intro i h₁ h₂
    simp only [List.getElem_map,List.getElem_finRange,label,Fin.val_cast]
  have noPent : ¬ContainsExact H 5 := by
    rintro ⟨f,fInj,edges⟩
    let Q : Pentagon G := ⟨label ∘ f,once.comp fInj,edges⟩
    have apart : Separate P Q := by
      intro i j clash
      have there : Q.vertex j∈xs := List.getElem_mem (l:=xs) (f j).isLt
      have onP : P.vertex i∈P.list := List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
      exact away _ there (clash ▸ onP)
    have larger : PackAt G 2 := ⟨[P,Q],rfl,by simpa using apart⟩
    have exactly := maximal.2 2 larger
    omega
  have cap := (lastPentagonPackFact% Erdos556External.C8PentagonPacking.remainderCap) H small
    (fun h=>nt (exact_cycle_of_induced G label once h)) noPent
    (fun h=>ne (exact_cycle_of_induced G label once h))
  have count : H.edgeCount=G.edgeCountIn xs := by
    rw [←H.edgeCountIn_finRange,Graph.edgeCountIn_induced,indexed]
  rwa [count] at cap

private theorem numeric {r d : Nat} (lo : 22≤r) (hi : r≤24) (fits : d≤r)
    (first : 4*(r+5)+20≤5+r+d+C8BipartiteCaps.cap r) :
    4*(r+5)+20 > 5+r+d+(d-1)+(d+2*(r-d))+C8BipartiteCaps.cap (r-d) := by
  have checked : ∀ (r d : Fin 25),22≤r.val → d.val≤r.val →
      4*(r.val+5)+20≤5+r.val+d.val+C8BipartiteCaps.cap r.val →
      4*(r.val+5)+20 > 5+r.val+d.val+(d.val-1)+(d.val+2*(r.val-d.val))+
        C8BipartiteCaps.cap (r.val-d.val) := by decide +kernel
  exact checked ⟨r,by omega⟩ ⟨d,by omega⟩ lo fits first

theorem contains {n : Nat} (G : Graph n) (lo : 27≤n) (hi : n≤29)
    (nt : ¬ContainsExact G 3) (maximal : MaximalPack G 1) (dense : 4*n+20≤G.edgeCount) :
    ContainsExact G 8 := by
  classical
  by_contra ne
  obtain ⟨ps,one,_⟩ := maximal.1
  obtain ⟨P⟩ : Nonempty (Pentagon G) := by
    cases ps with
    | nil => simp at one
    | cons P rest => exact ⟨P⟩
  obtain ⟨out,nd,fresh,_,perm,size⟩ := Graph.partition_around P.vertex P.once
  let D := out.filter (fun x=>decide (G.degreeIn P.list x=2))
  let W := out.filter (fun x=>decide (G.degreeIn P.list x≠2))
  have outClear (x : Fin n) (mem : x∈out) : x∉P.list := by
    intro onP
    obtain ⟨j,_,label⟩ := List.mem_map.mp onP
    exact fresh x mem j label.symm
  have fromD (x : Fin n) : x∈D ↔ x∈out ∧ G.degreeIn P.list x=2 := by simp [D]
  have fromW (x : Fin n) : x∈W ↔ x∈out ∧ G.degreeIn P.list x≠2 := by simp [W]
  have ndD : D.Nodup := nd.filter _
  have ndW : W.Nodup := nd.filter _
  have together : (W++D).Nodup := List.nodup_append.mpr ⟨ndW,ndD,by
    intro a aW b bD eq
    exact ((fromW a).mp aW).2 (eq.symm ▸ ((fromD b).mp bD).2)⟩
  have split : out.Perm (W++D) := by
    apply (List.perm_ext_iff_of_nodup nd together).mpr
    intro x
    refine ⟨fun a=>List.mem_append.mpr ?_,fun a=>?_⟩
    · by_cases strong : G.degreeIn P.list x=2
      · exact Or.inr ((fromD x).mpr ⟨a,strong⟩)
      exact Or.inl ((fromW x).mpr ⟨a,strong⟩)
    rcases List.mem_append.mp a with a|a
    · exact ((fromW x).mp a).1
    exact ((fromD x).mp a).1
  have splitLen := split.length_eq
  rw [List.length_append] at splitLen
  have sizeW : W.length=out.length-D.length := by omega
  have lim : out.length≤24 := by omega
  have pentCap := C8PentagonPair.inside G P nt
  have capWhole := exteriorCap G P maximal nt ne out lim nd outClear
  have capWeak := exteriorCap G P maximal nt ne W (by omega) ndW
    (fun x mem=>outClear x ((fromW x).mp mem).1)
  have capPaid := payment G P nt out
  change (out.map (G.degreeIn P.list)).sum≤out.length+D.length at capPaid
  have combined : G.edgeCount=G.edgeCountIn out+G.edgeCountIn P.list+(out.map (G.degreeIn P.list)).sum := by
    have e := G.edgeCountIn_perm perm
    rw [Graph.edgeCountIn_finRange,Graph.edgeCountIn_append] at e
    exact e
  have low : 22≤out.length := by omega
  have first : 4*(out.length+5)+20≤5+out.length+D.length+C8BipartiteCaps.cap out.length := by omega
  have cannot := numeric low lim (by omega) first
  have strong (x : Fin n) (mem : x∈D) : x∉P.list ∧ G.degreeIn P.list x=2 :=
    ⟨outClear x ((fromD x).mp mem).1,((fromD x).mp mem).2⟩
  have noStrong (x : Fin n) (mem : x∈W) : x∉P.list ∧ x∉D :=
    ⟨outClear x ((fromW x).mp mem).1,fun d=>((fromW x).mp mem).2 ((fromD x).mp d).2⟩
  have capInside := C8PentagonExteriorBounds.inside G P nt ne D ndD strong
  have capAcross := C8PentagonExteriorBounds.across G P nt ne D W ndD ndW strong noStrong
  have peeled := G.edgeCountIn_perm split
  rw [Graph.edgeCountIn_append] at peeled
  rw [sizeW] at capWeak capAcross
  omega

def TriangleBranch : Prop :=
  ∀ n (G : Graph n),22≤n → n≤29 → G.IsTwoConnected →
    (∀ x,5≤G.degreeIn (List.finRange n) x) → 4*n+20≤G.edgeCount →
    ContainsExact G 3 → ContainsExact G 8

theorem ramsey_from_triangle (triangle : TriangleBranch) : RamseyProperty 8 29 :=
  C8PentagonTightPacking.ramsey_from_triangle_and_single_late_pentagon
    ⟨triangle,fun _ G lo hi _ _ dense nt max=>contains G lo hi nt max dense⟩

#print axioms contains
#print axioms ramsey_from_triangle
end Erdos556External.C8LastPentagon
