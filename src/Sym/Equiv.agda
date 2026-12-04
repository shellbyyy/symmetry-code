module Sym.Equiv where
-- module for chapter 2.9 Equivalences

open import Sym.Sum
open import Sym.Op
open import Sym.Prod
open import Sym.Id
open import Agda.Primitive

-- Definition 2.9.1
-- meant as isContr(X) = Sum (c : X) ((x : X) -> (c ＝ x))
isContr : ∀ {ℓ} (X : Set ℓ) -> Set ℓ
isContr X = Σ X (λ c → (x : X) -> (c ＝ x))

≡-isContr : ∀ {ℓ} {X : Set ℓ} (x : X) -> isContr (Id x x)
≡-isContr x = refl' , λ { (refl x) → refl' }

-- The singleton type for a : X
singleton : ∀ {ℓ} (X : Set ℓ) -> (a : X) -> Set ℓ
singleton X a = Σ X (λ x → (a ＝ x))

-- Lemma 2.9.2: For any types X and a : X the singleton type singleton X a is contractible
lemma292 : ∀ {ℓ} (X : Set ℓ) -> (a : X) -> isContr(singleton X a)
lemma292 X a = (a , refl a) , (λ {(x , refl a) → refl'})

-- Definition 2.9.3: Pre-Image / Fiber and equivalence
preImage : ∀ {ℓ} {X : Set ℓ} -> {Y : Set ℓ} -> (f : X -> Y) -> (y : Y) -> Set ℓ
preImage {ℓ} {X} f y = Σ X (λ x -> (y ＝ (f x)))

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

  gfx≡x : {x : X} -> Id (g (f x)) x
  gfx≡x {x} = 
    let y = f x
        x-preImage : preImage f y
        x-preImage = x , refl'
        gfx-preImage : preImage f y
        gfx-preImage = g y , fgy≡y
    in  ap fst ((snd (preImageContr y)) x-preImage)

  private
    preImageG : (x : X) -> preImage g x
    preImageG x = f x , sym gfx≡x

    preImageConf 
      :  (x : X)
      -> (y1 y2 : Y)
      -> Id y1 y2
      -> (li : Id x (g y1))
      -> (ri : Id x (g y2))
      -> Id (y1 , li) (y2 , ri)
    preImageConf x y1 y2 (refl y1) (refl x) (refl x) = refl'

    preImageGUniq : (x : X) -> (o : preImage g x) -> Id (preImageG x) o
    preImageGUniq x (y , yp) = 
      let pigs = preImageG x
      in  preImageConf x (fst pigs) y (trans (ap f yp) (sym fgy≡y)) (snd pigs) yp

    preImageGContr : (x : X) -> isContr (preImage g x)
    preImageGContr x = preImageG x , preImageGUniq x

  equiv⁻¹ : Y ≅ X
  equiv⁻¹ = g , preImageGContr


≅-sym : ∀ {ℓ} {X Y : Set ℓ} -> (X ≅ Y) -> (Y ≅ X)
≅-sym {ℓ} {X} {Y} = Lemma296.equiv⁻¹ 

