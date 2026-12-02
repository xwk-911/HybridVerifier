  
                                                                          
  
                                                                             
                                                                           
                                                                               
                                                                            
                                                                            
                             
   

                     
/*@ Import Coq Require Import PVbench.Codeforces.examples_shard01.P090_1027G_x_mouse_in_the_campus.rocq.spec_lib */
/*@ Extern Coq
      (CatchesAll : Z -> Z -> list Z -> Prop)
      (Pre : Z -> Z -> Prop)
      (Spec : Z -> Z -> Z -> Prop)
      (Znth : {A} -> Z -> list A -> A -> A)
      (Zlength : {A} -> list A -> Z)
      (Forall : {A} -> (A -> Prop) -> list A -> Prop)
      (Permutation : {A} -> list A -> list A -> Prop)
*/

                                                                                                                   
                                                                                                                     
              
                            
                                  
  
              
                         
                          
                         
                           
                               
                                                         
                                                                 
                                                                              
                                         
                                                    
                                        
                                                                                      
                                                              
                                                         
                                                         
                                               
                                        
                                         
                                                            
                                                             
                                                            
                                                              
                                                            
                                                                         
                                                        
                                                                        
                                                                                                    
                                         
                                             
  
              
                                                              
                                                               
                                                              
                                                         
                                                                         
                                                                                
  

static unsigned long long pr[64], pe[64];                                         
static int nf;

                                               
  
                                                                              
                                                                               
                                              
static unsigned long long mulmod(unsigned long long a, unsigned long long b,
                                 unsigned long long modulus)
                             
           
                                                  
                                                     
                                              
                                           
          
                                         
                                          
  
{
    unsigned long long r = 0;
    a %= modulus;
    b %= modulus;
                  
                                                                  
                                   
                                                               
                                     
                                      
                                      
                                      
                                                          
      
    while (b) {
        if (b & 1) {
            r += a;
            if (r >= modulus)
                r -= modulus;
        }
        a <<= 1;
        if (a >= modulus)
            a -= modulus;
        b >>= 1;
    }
    return r;
}

static unsigned long long powmod(unsigned long long b, unsigned long long e,
                                 unsigned long long modulus)
                                     
           
                                                          
                                                     
                                                  
                                                  
          
                                                    
                                          
  
{
    unsigned long long r = 1 % modulus;
    b %= modulus;
                  
                                                                          
                                   
                                                               
                      
                                      
                                    
                                      
                                                            
      
    while (e) {
        if (e & 1)
            r = mulmod(r, b, modulus)                                                ;
        b = mulmod(b, b, modulus)                                                ;
        e >>= 1;
    }
    return r;
}

static unsigned long long gcd_(unsigned long long a, unsigned long long b)
                    
           
                           
                                         
                                      
          
                                 
                                          
  
{
                  
                                       
                               
                                           
                                           
                                    
      
    while (b) {
        unsigned long long t = a % b;
        a = b;
        b = t;
    }
    return a;
}

                                                                  
static unsigned long long order(unsigned long long x, unsigned long long modulus,
                                unsigned long long phi)
                               
           
                                                      
                                    
                                    
          
                                         
  
{
    if (modulus == 1)
        return 1;
    unsigned long long ord = phi, t = phi;
                  
                                                                      
                                                                   
                                                              
                                    
                                  
                                      
                                                                   
      
    for (unsigned long long q = 2; q * q <= t; q++)
        if (t % q == 0) {
                          
                                                                              
                                                                           
                                                                      
                                            
                                          
                                              
                                                                            
              
            while (t % q == 0)
                t /= q;
                          
                                                                              
                                                                           
                                                                      
                                            
                                          
                                              
                                                                           
              
            while (ord % q == 0 && powmod(x, ord / q, modulus) == 1)
                ord /= q;
        }
    if (t > 1)
                      
                                                                          
                                                                       
                                                                  
                                      
                                          
                                                                    
          
        while (ord % t == 0 && powmod(x, ord / t, modulus) == 1)
            ord /= t;
    return ord;
}

static unsigned long long x_, total_;

                                                                      
static void walk(int i, unsigned long long d, unsigned long long phi,
                 unsigned long long ord)
                                                                           
           
                                           
                                           
                                    
                                     
                                                     
                                                  
                                                                    
                                                                               
                                                        
                                                    
                                                        
                                                    
                                                                                 
          
                                                        
                                                    
                                                        
                                                    
                                                          
                                                                              
  
{
    if (i == nf) {
        if (d > 1)
            total_ += phi / ord;
        return;
    }
              
                                               
                                               
                                                                         
                                       
                                         
                                                         
                                                      
                                                                        
                                                                            
                                                                                   
                                                                                       
                                                            
                                                        
                                                            
                                                        
                                                                                     
      
    walk(i + 1, d, phi, ord)                              
                                                                      
                                                                                  ;
              
                                               
                                               
                                                                         
                                       
                                         
                                                         
                                                      
                                                                        
                                                                                   
                                                                          
                                                                                              
                                                            
                                                        
                                                            
                                                        
                                                              
                                                                                      
      
    unsigned long long p = pr[i], pk = 1, ph = 1;
                  
                               
                                                 
                                                 
                                                                           
                                         
                                              
                                
                                                               
                                           
                                                           
                                                        
                                                                          
                                                                    
                                                   
                                                              
                                                          
                                                              
                                                          
                                                                                        
      
    for (unsigned long long e = 1; e <= pe[i]; e++) {
        pk *= p;
        ph = (e == 1) ? p - 1 : ph * p;
                  
                                   
                                                     
                                                     
                                                                               
                                             
                                              
                                    
                                                                       
                                                   
                                               
                                                               
                                                            
                                                                              
                                                                        
                                                       
                                                                  
                                                              
                                                                  
                                                              
                                                                                            
          
        unsigned long long o = order(x_ % pk, pk, ph)
                                                                  ;
        unsigned long long g = gcd_(ord, o)                              ;
                  
                                   
                                                     
                                                     
                                                                               
                                             
                                              
                                             
                                               
                                                               
                                                            
                                                                              
                                                                       
                                                                      
                                                                              
                                                                      
                                                                  
                                                              
                                      
                                                                                       
                                                                        
                                                       
                                                                  
                                                              
                                                                  
                                                              
                                                                                            
          
        walk(i + 1, d * pk, phi * ph, ord / g * o)
                                                                          
                                                                                      ;
    }
}

                                      
static unsigned long long solver(unsigned long long m, unsigned long long x)
/*@
    Require
      2 <= m && m <= 100000000000000 && 1 <= x && x < m &&
      Pre(m, x) &&
      UInt64Array::undef_full(pr, 64) * UInt64Array::undef_full(pe, 64) *
      has_int_permission(&nf) * has_permission(&x_) * has_permission(&total_)
    Ensure
      Spec(m, x, __return) &&
      exists (factor_count : Z) (base : Z) (accumulator : Z),
        0 <= factor_count && factor_count <= 64 &&
        UInt64Array::seg_shape(pr, 0, factor_count) *
        UInt64Array::undef_seg(pr, factor_count, 64) *
        UInt64Array::seg_shape(pe, 0, factor_count) *
        UInt64Array::undef_seg(pe, factor_count, 64) *
        store_int(&nf, factor_count) * store(&x_, base) * store(&total_, accumulator)
*/
{
    unsigned long long t = m;
    nf = 0;
                  
                                                                             
                                       
                                                     
                                                               
                                      
                                                     
                                                 
                                                 
                                                  
                                                                                 
                                                              
                                                          
                                                              
                                                          
                                                                 
                                                         
      
    for (unsigned long long p = 2; p * p <= t; p++)
        if (t % p == 0) {
            pr[nf] = p;
            pe[nf] = 0;
                          
                                                                                 
                                                        
                                               
                                                             
                                                                       
                                              
                                                             
                                                         
                                                         
                                                      
                                                                      
                                                                                      
                                                                      
                                                                                        
                                                                      
                                                                      
                                                                                               
                                                                      
                                                                         
                                                                 
              
            while (t % p == 0) {
                t /= p;
                pe[nf] = pe[nf] + 1;
            }
            nf++;
        }
    if (t > 1) {
        pr[nf] = t;
        { pe[nf] = 1; nf++; }
    }
              
                                                                             
                                       
                                                     
                                                               
                                                      
                                                 
                                                 
                                                            
                                                              
                                                          
                                                              
                                                          
                                                                 
                                                         
      
              
                                                                             
                                       
                                                     
                                                               
                                                      
                                                 
                                                 
                                                            
                                                                    
                                                                 
                                                                     
                                                              
                                                          
                                                              
                                                          
                                                                 
                                                         
      
    x_ = x;
    total_ = 0;
    walk(0, 1, 1, 1)
                                                 ;
              
                                                         
                                                
                                       
                                                     
                                                               
                                                      
                                                 
                                                 
                                                            
                                                                           
                                                     
                                                              
                                                          
                                                              
                                                          
                                                                 
                                                           
      
    return total_ + 1;                                
}

                 
    
                               
                                           
                    
                                      
                
    
