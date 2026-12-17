module Sym.Equiv where
-- module for chapter 2.9 Equivalences

open import Sym.Sum
open import Sym.Op
open import Sym.Prod
open import Sym.Id
open import Agda.Primitive

-- Definition 2.9.1
-- meant as isContr(X) = Sum (c : X) ((x : X) -> (c == x))
isContr : ∀ {ℓ} (X : Set ℓ) -> Set ℓ
isContr X = Σ X (λ c → (x : X) -> (c == x))

≡-isContr' : ∀ {ℓ} {X : Set ℓ} {x y : X} -> (Id x y) -> isContr (Id x y)
≡-isContr' {ℓ} {X} {x} {.x} (refl .x) = refl' , λ { (refl x) → refl' }

≡-isContr : ∀ {ℓ} {X : Set ℓ} {x : X} -> isContr (Id x x)
≡-isContr {ℓ} {X} {x} = ≡-isContr' refl'

-- Prove Id (Σ A B) from Id A, isContr B(a)
Σ-id-contr
  : ∀ {ℓ} {A : Set ℓ} {B : A -> Set ℓ}
  -> (a1 a2 : A)
  -> Id a1 a2
  -> (b1 : B a1)
  -> (b2 : B a2)
  -> isContr (B a1)
  -> Id (a1 , b1) (a2 , b2)
Σ-id-contr {ℓ}{A}{B} a1 .a1 (refl .a1) b1 b2 (ci , cic) =
  Σ-id-dep B a1 b1 b2 (trans (sym (cic b1)) (cic b2))

-- The singleton type for a : X
singleton : ∀ {ℓ} (X : Set ℓ) -> (a : X) -> Set ℓ
singleton X a = Σ X (λ x → (a == x))

-- Lemma 2.9.2: For any types X and a : X the singleton type singleton X a is contractible
lemma292 : ∀ {ℓ} (X : Set ℓ) -> (a : X) -> isContr(singleton X a)
lemma292 X a = (a , refl a) , (λ {(x , refl a) → refl'})

-- Definition 2.9.3: Pre-Image / Fiber and equivalence
preImage : ∀ {ℓ} {X : Set ℓ} -> {Y : Set ℓ} -> (f : X -> Y) -> (y : Y) -> Set ℓ
preImage {ℓ} {X} f y = Σ X (λ x -> (y == (f x)))

isEquiv : ∀ {ℓ} {X : Set ℓ} -> { Y : Set ℓ} -> (f : X -> Y ) -> Set ℓ
isEquiv {ℓ} {X} {Y} f = Π Y (λ y -> isContr(preImage f y))

-- Definition 2.9.5: Two types X and Y are equivalent if there exists an equivalence between the two Types
_≅_ : ∀ {ℓ} (X Y : Set ℓ) -> Set ℓ
X ≅ Y = Σ (X -> Y) isEquiv

-- For any type X the identity function id_X is an equivalence from X to X.
≅-refl : ∀ {ℓ} {X : Set ℓ} -> X ≅ X
≅-refl {ℓ} {X} = id , λ { x → (x , refl') , λ { ( x' , refl x ) → refl' } }

module Lemma296
  {ℓ : Level} 
  {X Y : Set ℓ}
  (equiv : X ≅ Y)
  where

  f : X -> Y
  f = fst equiv

  preImageContr : (y : Y) -> isContr (preImage f y)
  preImageContr = snd equiv 

  g : Y -> X 
  g y = fst (fst (preImageContr y))
  
  fgy≡y : {y : Y} -> Id y (f (g y))
  fgy≡y {y} = snd (fst (preImageContr y))

  x≡gfx : {x : X} -> Id x (g (f x)) 
  x≡gfx {x} = sym (ap fst ((snd (preImageContr (f x))) (x , refl')))

  g-equiv : (x : X) -> isContr (preImage g x)
  g-equiv x = (f x , x≡gfx) , λ { (y , yp) → 
    Σ-id-contr (f x) y (trans (ap f yp) (sym fgy≡y)) (x≡gfx) yp (≡-isContr' (x≡gfx)) }

  equiv⁻¹ : Y ≅ X
  equiv⁻¹ = g , g-equiv


≅-sym : ∀ {ℓ} {X Y : Set ℓ} -> (X ≅ Y) -> (Y ≅ X)
≅-sym {ℓ} {X} {Y} = Lemma296.equiv⁻¹ 


