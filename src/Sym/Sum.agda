module Sym.Sum where

open import Agda.Primitive

module _
  where
    -- NOTE: see https://spcfox.github.io/agda-unimath/foundation.dependent-pair-types.html
    -- TODO: not sure why ⊔ the max of them? maybe because ℓ' must be included??
    data Σ {ℓ ℓ' : Level} (X : Set ℓ) (Y : X → Set ℓ') : Set (ℓ ⊔ ℓ') where
        _,_ : (a : X) -> (b : Y a) -> Σ X Y

module _ 
  where
    -- aaaaah why the same here as in Id.agda where X,Y,ℓ,ℓ' in module gives meta variable 
    -- error/invisible goal wtf
    fst : {ℓ ℓ' : Level} -> {X : Set ℓ} -> {Y : X -> Set ℓ'} -> (Σ X Y) -> X
    fst (a , _) = a

    snd : {ℓ ℓ' : Level} -> {X : Set ℓ} -> {Y : X -> Set ℓ'} -> (z : Σ X Y) -> Y (fst z)
    snd (a , b) = b

    -- TODO: define by using rec function



