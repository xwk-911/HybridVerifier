                                                                                                   
                                               
                                                            

                                                                                                 
                                                                                             
                                                                                         
                                                                                             
                                                        

                                                                                        
                                     

                                                                                                 
                                                                                      
                                                                                            
                                                                                                  
                                                                                   
                                                                                                   
                                                                   

#ifndef vec_h
#define vec_h

void *malloc(unsigned int size);
void *realloc(void *ptr, unsigned int size);
void free(void *ptr);

                                                            
struct veci_t {
    int    size;
    int    cap;
    int*   ptr;
};
typedef struct veci_t veci;

void veci_new    (veci* v);
void veci_delete (veci* v);
int* veci_begin  (veci* v);
int  veci_size   (veci* v);
void veci_resize (veci* v, int k);                          
void veci_push   (veci* v, int e);

                                   
struct vecp_t {
    int    size;
    int    cap;
    void** ptr;
};
typedef struct vecp_t vecp;

void   vecp_new    (vecp* v);
void   vecp_delete (vecp* v);
void** vecp_begin  (vecp* v);
int    vecp_size   (vecp* v);
void   vecp_resize (vecp* v, int k);                          
void   vecp_push   (vecp* v, void* e);

#endif

