module
import all C30BlockSupport
import all C30ExteriorRecruit

/-! Christian Hissibini, private. A support of w+1 arrivals suffices
to force exact separation w when there are at most 2w positions.
The construction reuses the safe supports of C30 and the transport
of disjoint entrance paths, without a numerical profile. -/
namespace Erdos556External.C16DepartureSeven

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open scoped Classical
set_option autoImplicit false
universe u

theorem separated {p w : Nat} (roof : p<2*w)
    (f : Fin (w+1) → Fin (p+1)) (inj : Function.Injective f) :
    ∃ i j,(f i).val+w=(f j).val := by
  let fold (i : Fin (w+1)) : Fin w :=
    ⟨if (f i).val<w then (f i).val else (f i).val-w,by
      have := (f i).isLt
      split <;> omega⟩
  by_contra! absent
  have embed : Function.Injective fold := by
    intro i j same
    have eq := congrArg Fin.val same
    change (if (f i).val<w then (f i).val else (f i).val-w)=
      (if (f j).val<w then (f j).val else (f j).val-w) at eq
    have a := absent i j
    have b := absent j i
    apply inj
    apply Fin.ext
    split at eq <;> split at eq <;> omega
  have impossible := Fintype.card_le_of_injective fold embed
  rw [Fintype.card_fin,Fintype.card_fin] at impossible
  omega

theorem route_from_safe_support {V : Type u} [Fintype V] {p w : Nat} (G : SimpleGraph V)
    (connected : ∀ S : Set V, S.ncard<w+1 → (G.induce Sᶜ).Connected)
    (P : Path G.Adj (p+1)) (B : Finset V) (outside : ∀ k,P.vertex k∉B)
    (safe : C30EarAugment.SafeSupport G B) 
    (arrive : w+1≤B.card) (room : w≤p)
    (roof : p<2*w) :
    ∃ i j : Fin (p+1), i.val+w=j.val ∧
      ∃ q : Nat,3≤q ∧ ∃ Q : Path G.Adj (q+1),
        (∀ a b,P.vertex a≠Q.vertex b) ∧
        G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩) ∧
        G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j) := by
  classical
  let A : Finset V := Finset.univ.image P.vertex
  have sizeA : A.card=p+1 := by
    simp only [A,Finset.card_image_of_injective _ P.injective,Finset.card_univ,Fintype.card_fin]
  let d := w+1
  obtain ⟨a,b,injectA,injectB,length,paths,valid,disjoint⟩ :=
    RoutePathTransport.recruit_indexed G d (fun S small=>connected S (by omega))
      A B (by rw [sizeA];dsimp only [d];omega) arrive
  have onP (r : Fin d) : ∃ i : Fin (p+1),P.vertex i=a r := by
    obtain ⟨i,_,same⟩ := Finset.mem_image.mp (valid r).1
    exact ⟨i,same⟩
  let f : Fin d → Fin (p+1) := fun r=>Classical.choose (onP r)
  have realizes (r : Fin d) : P.vertex (f r)=a r := Classical.choose_spec (onP r)
  have injF : Function.Injective f := by
    intro r s same
    apply injectA
    exact (realizes r).symm.trans ((congrArg P.vertex same).trans (realizes s))
  obtain ⟨i,j,gap⟩ := separated roof f injF
  have different : i≠j := by intro same;subst j;omega
  obtain ⟨walk,simple,qLong,inside⟩ := safe (b i) (valid i).2.1 (b j) (valid j).2.1
    (fun same=>different (injectB same))
  let q := walk.length
  let Q : Path G.Adj (q+1) := RoutePathTransport.toIndexed walk simple
  have startQ : Q.vertex ⟨0,by omega⟩=b i := walk.getVert_zero
  have endQ : Q.vertex ⟨q,by omega⟩=b j := walk.getVert_length
  have contained (t : Fin (q+1)) : Q.vertex t∈B :=
    inside _ (walk.getVert_mem_support _)
  have apart (r : Fin (p+1)) (s : Fin (q+1)) : P.vertex r≠Q.vertex s :=
    fun same=>outside r (same.symm ▸ contained s)
  have cleanP (r : Fin d) (t : Fin (length r+1)) (s : Fin (p+1))
      (same : (paths r).vertex t=P.vertex s) : (paths r).vertex t=P.vertex (f r) := by
    have member : (paths r).vertex t∈A := by
      rw [same]
      exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩
    exact ((valid r).2.2.2.2.1 t member).trans (realizes r).symm
  have cleanFirst (t : Fin (length i+1)) (s : Fin (q+1))
      (same : (paths i).vertex t=Q.vertex s) : (paths i).vertex t=Q.vertex ⟨0,by omega⟩ :=
    ((valid i).2.2.2.2.2 t (same.symm ▸ contained s)).trans startQ.symm
  have cleanLast (t : Fin (length j+1)) (s : Fin (q+1))
      (same : (paths j).vertex t=Q.vertex s) : (paths j).vertex t=Q.vertex ⟨q,by omega⟩ :=
    ((valid j).2.2.2.2.2 t (same.symm ▸ contained s)).trans endQ.symm
  obtain ⟨n,routeLong,R,cross,enter,leave⟩ := CompatibleExteriorRoute.from_two_routes
    (fun _ _ edge=>edge.symm) P Q apart (f i) (f j) ⟨0,by omega⟩ ⟨q,by omega⟩
    (paths i) (paths j) ((valid i).2.2.1.trans (realizes i).symm)
    ((valid i).2.2.2.1.trans startQ.symm) ((valid j).2.2.1.trans (realizes j).symm)
    ((valid j).2.2.2.1.trans endQ.symm) (cleanP i) (cleanP j)
    cleanFirst cleanLast (disjoint i j different) (Or.inl (by simpa using qLong))
  exact ⟨f i,f j,gap,n,routeLong,R,cross,enter,leave⟩


theorem route_width {V : Type u} [Fintype V] {p δ k w : Nat}
    (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (minimum : ∀ v,δ≤degree G.Adj v) (absent : ¬Extends P)
    (network : ∀ D : Set V,D.ncard<k → (G.induce Dᶜ).Connected)
    (links : w+1≤k) (dense : Fintype.card V+1≤4*δ)
    (margin : p+5≤4*(δ-6)) (width : w≤7) (long : w≤p) (roof : p<2*w) :
    (∃ i j : Fin (p+1),i.val+w=j.val ∧
      ∃ q : Nat,3≤q ∧ ∃ Q : Path G.Adj (q+1),(∀ a b,P.vertex a≠Q.vertex b) ∧
      G.Adj (P.vertex i) (Q.vertex 0) ∧ G.Adj (Q.vertex (Fin.last q)) (P.vertex j)) ∨
    (∀ v : Outside P,Nat.card {z : Outside P //
      (GraphPathComponents.outsideGraph G P).Reachable v z}≤2) := by
  rcases C30ExteriorRecruit.recruit (threshold:=7) G minimum (by decide) P margin absent with
    ⟨D,high⟩|small
  · have available : δ-(p+2)/2+(p+2)/2≤δ := by omega
    have budget : Fintype.card V < p+1+7+7*(δ-(p+2)/2) := by omega
    obtain ⟨S,covered,apart,safe⟩ :=
      C30BlockSupport.ready (arrivals:=w+1) G P D (by decide) (by omega) high minimum absent available budget
    exact Or.inl (route_from_safe_support G (fun D h=>network D (h.trans_le links))
      P S apart safe covered long roof)
  exact Or.inr small

theorem route {V : Type u} [Fintype V] {p δ k : Nat}
    (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (minimum : ∀ v,δ≤degree G.Adj v) (absent : ¬Extends P)
    (network : ∀ D : Set V,D.ncard<k → (G.induce Dᶜ).Connected)
    (links : 8≤k) (dense : Fintype.card V+1≤4*δ) (stock : 11≤δ)
    (long : 10≤p) (roof : p≤13) :
    (∃ i j : Fin (p+1),i.val+7=j.val ∧
      ∃ q : Nat,3≤q ∧ ∃ Q : Path G.Adj (q+1),(∀ a b,P.vertex a≠Q.vertex b) ∧
      G.Adj (P.vertex i) (Q.vertex 0) ∧ G.Adj (Q.vertex (Fin.last q)) (P.vertex j)) ∨
    (∀ v : Outside P,Nat.card {z : Outside P //
      (GraphPathComponents.outsideGraph G P).Reachable v z}≤2) :=
  route_width (w:=7) G P minimum absent network links dense (by omega) (by decide) (by omega) (by omega)

#print axioms separated
#print axioms route_from_safe_support
#print axioms route_width
#print axioms route
end Erdos556External.C16DepartureSeven
